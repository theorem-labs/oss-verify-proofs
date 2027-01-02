(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IBoundary IBoundary14 IRtLink14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DTop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.Infl Require ITop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The deflate side (Bridge/DEmit and Bridge/DMatch). *)
Lemma br_compress_call : BrCompressCall.
Proof. exact OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit.DTop.br_compress_call. Qed.

(** The inflate side (Bridge/Infl), at 1.4. *)
Lemma br_uncompress_call14 : BrUncompressCall14.
Proof. exact OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Bridge.Infl.ITop.br_uncompress_call. Qed.

Lemma no_ckfail : NoCkFail.
Proof. exact (harness_no_ckfail_all14 br_compress_call br_uncompress_call14). Qed.
