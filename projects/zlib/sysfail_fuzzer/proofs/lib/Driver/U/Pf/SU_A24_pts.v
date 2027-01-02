(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A24_lbl.
Open Scope Z_scope.

Lemma SU_IB_ENTRY_arm : SU_IB_ENTRY = SU_ARM_ENTRY 24.
Proof. vm_compute. reflexivity. Qed.

Lemma SU_IB_EXIT_depi : SU_IB_EXIT = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.
