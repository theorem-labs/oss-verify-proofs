(* SPDX-License-Identifier: MIT *)
(** [Statements.asan_ubsan_bound_good], from [lib/ck/ClsTops]: the classifier program accepts every input, so it
    rejects none. *)
From Stdlib Require Import QArith.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require ClsTops.

Theorem asan_ubsan_bound_good_holds : Statements.asan_ubsan_bound_good (0 # 1).
Proof. exact OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck.ClsTops.asan_ubsan_bound_good_holds. Qed.
