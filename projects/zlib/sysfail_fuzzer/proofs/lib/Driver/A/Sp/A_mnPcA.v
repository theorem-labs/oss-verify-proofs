(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

 
Definition AMAIN : Z := AddrAS.f_main.
 
Definition ARA : Z := (addr! (AddrAS.f_libc_start_main_stage2 + 0x44)).
 
Definition AGP : Z := AddrAS.l___global_pointer_.

Lemma AMAIN_eq : AMAIN = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_main.
Proof. reflexivity. Qed.

Lemma ARA_eq : ARA = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.f_libc_start_main_stage2 + 0x44.
Proof. reflexivity. Qed.

Lemma AGP_eq : AGP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.l___global_pointer_.
Proof. reflexivity. Qed.
