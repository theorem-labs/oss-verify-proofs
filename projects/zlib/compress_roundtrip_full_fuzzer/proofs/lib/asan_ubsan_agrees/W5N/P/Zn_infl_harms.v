(* W5N (                  , N6: gzip and auto-detect). NEW. The gzip header's nine arms on rt292, each from PATGz to
   LINV, at every flush: Zn_infl_loop0.harms_ok, the hypothesis the loop (dispatch_spec0) and the top take. *)

From Stdlib Require Import ZArith.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_loop0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_hcrc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_comment.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_name.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_extra.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_exlen.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_os.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_time.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_infl_a_flags.

Lemma harms_ok_all : forall flush, harms_ok flush.
Proof.
  intros flush. constructor.
  - apply arm_FLAGS_okz.
  - apply arm_TIME_okz.
  - apply arm_OS_okz.
  - apply arm_EXLEN_okz.
  - apply arm_EXTRA_okz.
  - apply arm_NAME_okz.
  - apply arm_COMMENT_okz.
  - apply arm_HCRC_okz.
  - apply arm_BAD_okz.
Qed.
