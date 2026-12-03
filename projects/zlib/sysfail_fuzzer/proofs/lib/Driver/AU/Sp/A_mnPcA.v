(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

 
Definition AMAIN : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_main.
 
Definition ARA : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_libc_start_main_stage2 + 0x44)).
 
Definition AGP : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.l___global_pointer_.

Lemma AMAIN_eq : AMAIN = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_main.
Proof. reflexivity. Qed.

Lemma ARA_eq : ARA = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_libc_start_main_stage2 + 0x44.
Proof. reflexivity. Qed.

Lemma AGP_eq : AGP = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.l___global_pointer_.
Proof. reflexivity. Qed.
