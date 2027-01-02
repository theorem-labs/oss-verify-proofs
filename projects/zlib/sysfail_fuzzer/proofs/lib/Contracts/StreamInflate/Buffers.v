(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Import Spec.

Record buffers := locate {
  data : input;
  source : Z;
  dest : Z;
  head : Z;
  garbage : list byte
}.
