(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS SAUSpFrame.
Local Open Scope Z_scope.
Definition ENTRY : Z := addr! (AddrAUS.f_dsl_step + 0x1504).
Definition WI : Z := addr! (AddrAUS.f_dsl_step + 0x1514).
Definition WHICH : Z := addr! (AddrAUS.f_dsl_step + 0x1520).
Definition BASE : Z := addr! (AddrAUS.f_dsl_step + 0x3100).
Definition MODE : Z := addr! (AddrAUS.f_dsl_step + 0x310c).
Definition IR : Z := addr! (AddrAUS.f_dsl_step + 0x1544).
Definition IR2 : Z := addr! (AddrAUS.f_dsl_step + 0x3b18).
Definition HSET : Z := addr! (AddrAUS.f_dsl_step + 0x3b38).
Definition NOTE : Z := addr! (AddrAUS.f_dsl_step + 0x3b5c).
Definition JOIN : Z := addr! (AddrAUS.f_dsl_step + 0x3b40).
Definition ARG : Z := addr! (AddrAUS.f_dsl_step + 0x3130).
Definition COMPRESS : Z := addr! (AddrAUS.f_dsl_step + 0x3b0c).
Definition FMT : Z := AddrAUS.d___str__58.
Lemma entry : ENTRY=SAU_ARM_ENTRY 15. Proof. reflexivity. Qed.
