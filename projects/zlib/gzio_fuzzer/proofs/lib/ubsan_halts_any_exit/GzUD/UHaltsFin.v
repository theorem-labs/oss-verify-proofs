(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UModels UHaltsRows.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The row's fuel.  Only [um_fuel_ok] looks inside it: a conversion that unfolds [Z.to_nat] here would build
    2^62 successors. *)
Definition um_fuel : nat := Z.to_nat (2 ^ 62 + 4).

Lemma um_fuel_ok : 2 ^ 62 + 4 <= Z.of_nat um_fuel.
Proof. unfold um_fuel. rewrite Z2Nat.id by lia. lia. Qed.

Global Opaque um_fuel.

Definition gzio_halts_ubsan_fin (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations (gvs_of U.F_fpglue.FPP_gz) um_fuel zrd) :=
  gzio_halts_ubsan_vs um_fuel um_fuel_ok zrd OBL GzNameOk.name_ok.
