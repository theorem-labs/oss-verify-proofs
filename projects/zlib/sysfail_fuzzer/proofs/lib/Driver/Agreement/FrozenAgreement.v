(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St Require MainEntryT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntryT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import CanonicalTraces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require Agreement.
From OSSVerify.Core Require Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images Statements.

Theorem asan_agrees_from_main :
  main_realizes Images.asan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St.MainEntryT.amain_atT -> Statements.asan_agrees.
Proof.
  intro M. apply Agreement.sanitizer_agrees.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.St.MainEntryT.asan_side_srzT traces (realizes_at_main _ _ M)).
Qed.

Theorem asan_ubsan_agrees_from_main :
  main_realizes Images.asan_ubsan OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntryT.amain_atT -> Statements.asan_ubsan_agrees.
Proof.
  intro M. apply Agreement.sanitizer_agrees.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntryT.asan_side_srzT traces (realizes_at_main _ _ M)).
Qed.
