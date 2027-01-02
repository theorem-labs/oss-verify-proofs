(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzOblAll GzOblC GzOblC11.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHandle MApiS MHarness MOpen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require GzPf80.
Local Open Scope Z_scope.

Definition gzio_halts_plain_rows (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel)
    (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open_c vsnprintf gfuel)
    (PF80 : pf80 vsnprintf) NAME_OK :=
  gzio_halts_plain_open vsnprintf gfuel (fun CE__ RN__ => gm_open_of_c vsnprintf gfuel (OPEN CE__ RN__))
    (fun CE__ => @gm_hrun CE__ vsnprintf gfuel GFUEL PF80) NAME_OK.

(** The row's fuel.  Only [gz_fuel_ok] looks inside it: a conversion that unfolds [Z.to_nat] here would build
    2^62 successors. *)
Definition gz_fuel : nat := Z.to_nat (2 ^ 62 + 4).

Lemma gz_fuel_ok : 2 ^ 62 + 4 <= Z.of_nat gz_fuel.
Proof. unfold gz_fuel. rewrite Z2Nat.id by lia. lia. Qed.

Global Opaque gz_fuel.

Definition gzio_halts_plain_fin NAME_OK :=
  gzio_halts_plain_rows (gvs_of F_fpglue.FPP_gz) gz_fuel gz_fuel_ok
    (fun CE__ RN__ => @gm_open_c_inst CE__ RN__ gz_fuel) GzPf80.pf80_gvs NAME_OK.
