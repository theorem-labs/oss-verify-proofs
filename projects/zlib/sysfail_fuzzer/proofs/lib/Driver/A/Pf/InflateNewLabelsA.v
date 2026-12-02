(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import AddrAS SASpFrame.
Local Open Scope Z_scope.
Definition ENTRY:Z:=addr! (AddrAS.f_dsl_step+0xb30).
Definition NEW:Z:=addr! (AddrAS.f_dsl_step+0x2f1c).
Definition PLAIN:Z:=addr! (AddrAS.f_dsl_step+0x2f40).
Definition DEEP:Z:=addr! (AddrAS.f_dsl_step+0x3b04).
Definition NOTE:Z:=addr! (AddrAS.f_dsl_step+0x3b24).
Definition PUT:Z:=addr! (AddrAS.f_dsl_step+0x3d14).
Definition MSG:Z:=addr! (AddrAS.f_dsl_step+0x3cfc).
Definition FLAG:Z:=addr! (AddrAS.f_dsl_step+0x2dbc).
Definition FLAG_EMPTY:Z:=addr! (AddrAS.f_dsl_step+0x2f0c).
Definition FORMAT:=AddrAS.d___str__56.
Definition DEPI:=SA_DEPI.
Lemma entry:ENTRY=SA_ARM_ENTRY 14. Proof. reflexivity. Qed.
