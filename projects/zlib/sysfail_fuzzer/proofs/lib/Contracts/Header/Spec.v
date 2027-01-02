(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.

Record input := args { initial : inflate_state; identifier : Z; header : gz_header }.
Definition result := (inflate_state * Z * gz_header)%type.
Definition model i := InflateApi2.inflateGetHeader_m (initial i) (identifier i) (header i).
Definition layout := Write.layout input result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
