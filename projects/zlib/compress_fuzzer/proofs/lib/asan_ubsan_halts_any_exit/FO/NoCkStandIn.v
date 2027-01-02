(* SPDX-License-Identifier: MIT *)
(** * FO.NoCkStandIn — the one hypothesis of compress_fuzzer's plain halts

    [NoCkFail] is [harness_no_ckfail_all]'s conclusion verbatim.
    Both of its premises are cited: [BrCompressCall] is [Bridge.DEmit.DTop.br_compress_call]
    and [BrUncompressCall] is [Bridge.Infl.ITop.br_uncompress_call].  This file admits nothing.

    zlib 1.4: the uncompress premise is
    [IBoundary14.BrUncompressCall14] (RT's inflate at 1.4), and the round-trip side is
    [IRtLink14.harness_no_ckfail_all14] over [IBoundary14.harness_no_ckfail14] and the ten
    RtL<L>ZRt14 producers.  [NoCkFail]'s statement is unchanged. *)

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IBoundary IBoundary14 IRtLink14.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require DTop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.Infl Require ITop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** The deflate side (Bridge/DEmit and Bridge/DMatch). *)
Lemma br_compress_call : BrCompressCall.
Proof. exact OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit.DTop.br_compress_call. Qed.

(** The inflate side (Bridge/Infl), at 1.4. *)
Lemma br_uncompress_call14 : BrUncompressCall14.
Proof. exact OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.Infl.ITop.br_uncompress_call. Qed.

Lemma no_ckfail : NoCkFail.
Proof. exact (harness_no_ckfail_all14 br_compress_call br_uncompress_call14). Qed.
