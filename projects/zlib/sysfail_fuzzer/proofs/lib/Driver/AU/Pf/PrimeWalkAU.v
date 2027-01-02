(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
Local Open Scope Z_scope.

Definition SA9_ENTRY : Z := addr! (AddrAUS.f_dsl_step + 0x11f8).
Definition SA9_RET_WD : Z := addr! (AddrAUS.f_dsl_step + 0x1210).
Definition SA9_RET_U8 : Z := addr! (AddrAUS.f_dsl_step + 0x121c).
Definition SA9_RET_U16 : Z := addr! (AddrAUS.f_dsl_step + 0x1228).
Definition SA9_NTEST : Z := addr! (AddrAUS.f_dsl_step + 0x1244).
Definition SA9_RET_PEND : Z := addr! (AddrAUS.f_dsl_step + 0x1258).
Definition SA9_RESET : Z := addr! (AddrAUS.f_dsl_step + 0x126c).
Definition SA9_RET_RESET : Z := addr! (AddrAUS.f_dsl_step + 0x1274).
Definition SA9_RET_HSET : Z := addr! (AddrAUS.f_dsl_step + 0x1294).
Definition SA9_RET_PRIME : Z := addr! (AddrAUS.f_dsl_step + 0x12cc).
Definition SA9_RET_PEND2 : Z := addr! (AddrAUS.f_dsl_step + 0x12e0).
Definition SA9_RET_NOTE : Z := addr! (AddrAUS.f_dsl_step + 0x1304).
Definition SA9_BAIL : Z := addr! (AddrAUS.f_dsl_step + 0x1308).
Definition SA9_FMT : Z := AddrAUS.d___str__52.
Lemma entry_address : SA9_ENTRY=SAU_ARM_ENTRY 9. Proof. reflexivity. Qed.
