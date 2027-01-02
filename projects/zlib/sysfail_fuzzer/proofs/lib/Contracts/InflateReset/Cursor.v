(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require Import Spec.

Record cursor := locate {
  before : inflate_state; strm : zstrm; resident : inflate_state;
  state_ptr : Z; window_ptr : Z; head_ptr : Z
}.
Definition logical c := args (before c) (strm c) Reset.
