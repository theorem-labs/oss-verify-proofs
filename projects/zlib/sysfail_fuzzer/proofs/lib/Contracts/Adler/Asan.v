(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA Require AdlA_closed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullAsan WideAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Import Spec ShadowCall.

Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA.CkAIface.
Definition image := NullAsan.adler.
Theorem verified : contract (abi image).
Proof. lift_machine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AU21e.CkA.AdlA_wrap.adler32_proofA WideAsan.adler32_z). Qed.
Theorem adler32_A : adler32_stmtA.
Proof. recover image verified. Qed.
