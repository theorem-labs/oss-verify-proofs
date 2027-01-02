(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A24_lbl.
Open Scope Z_scope.

Lemma S_IB_ENTRY_arm : S_IB_ENTRY = S_ARM_ENTRY 24.
Proof. vm_compute. reflexivity. Qed.

Lemma S_IB_EXIT_depi : S_IB_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.
