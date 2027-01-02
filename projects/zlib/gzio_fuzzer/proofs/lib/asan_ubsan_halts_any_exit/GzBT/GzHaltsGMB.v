(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep I_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require MWRowsGUW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarness MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvDefs D_instG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsB.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst.GzModels.
Module WU := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW.MWRowsGUW.

Section HaltsGM.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable emit : list Z -> M GSt unit.
Hypothesis VPRL : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Hypothesis PF80 : pf80 vsnprintf.
(** The forced walk's harness contract at every ceiling, at GzModels' functions. *)
Hypothesis FUZZ_ALL :
  fuzz_gz_all GM.gm_strerror vsnprintf (fun CE => @GM.gm_d_init2 CE) GM.gm_d_deflate GM.gm_d_reset GM.gm_d_params
    (fun CE => @GM.gm_d_end CE) (fun CE => @GM.gm_i_init2 CE) (@GM.gm_i_inflate (ceiling_of_sp 0)) GM.gm_i_reset (fun CE => @GM.gm_i_end CE)
    gfuel emit.

Theorem gzio_halts_both_gm :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).
Proof.
  eapply (@gzio_halts_both_inst2 GM.GDS GM.gm_strerror vsnprintf (fun CE => @GM.gm_d_init2 CE) GM.gm_d_deflate
            GM.gm_d_reset GM.gm_d_params (fun CE => @GM.gm_d_end CE) (fun CE => @GM.gm_i_init2 CE) (@GM.gm_i_inflate (ceiling_of_sp 0))
            GM.gm_i_reset (fun CE => @GM.gm_i_end CE) gfuel emit (call_abs WU.gm_dvalid vsnprintf) fs_end).
  - intros RC FZ argv fs c Hv Hn Hs.
    exact (@drv_gz_inst (ceiling_of_sp 0) vsnprintf gfuel GFUEL emit RC VPRL (FZ (ceiling_of_sp 0)) PF80 argv fs c Hv
             Hn Hs).
  - exact FUZZ_ALL.
Qed.

End HaltsGM.
