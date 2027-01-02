(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge). NEW:        's W5N/P/Zn_infl_harms.v (md5                                 ), image-free, renamed to the U trees: the gzip header's nine arms each from PATGz to LINV, at every flush. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_loop0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_hcrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_comment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_name.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_extra.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_exlen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_os.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_time.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zn_infl_a_flags.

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
