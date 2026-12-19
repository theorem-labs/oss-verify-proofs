(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Import Spec.

Record cursors := locate { logical : input; source : Z; output : Z; space : Z }.
