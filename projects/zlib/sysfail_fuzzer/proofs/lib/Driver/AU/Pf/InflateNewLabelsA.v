(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS SAUSpFrame.
Local Open Scope Z_scope.
Definition ENTRY:Z:=addr! (AddrAUS.f_dsl_step+0xaa0).
Definition NEW:Z:=addr! (AddrAUS.f_dsl_step+0x3424).
Definition PLAIN:Z:=addr! (AddrAUS.f_dsl_step+0x3444).
Definition DEEP:Z:=addr! (AddrAUS.f_dsl_step+0x3468).
Definition NOTE:Z:=addr! (AddrAUS.f_dsl_step+0x3488).
Definition PUT:Z:=addr! (AddrAUS.f_dsl_step+0x34b0).
Definition MSG:Z:=addr! (AddrAUS.f_dsl_step+0x3498).
Definition FLAG:Z:=addr! (AddrAUS.f_dsl_step+0xad8).
Definition FLAG_EMPTY:Z:=addr! (AddrAUS.f_dsl_step+0xad8).
Definition FORMAT:=AddrAUS.d___str__57.
Definition DEPI:=SAU_DEPI.
Lemma entry:ENTRY=SAU_ARM_ENTRY 14. Proof. reflexivity. Qed.
