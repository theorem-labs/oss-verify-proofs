(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.

Record input := args {
  header : gz_header; initial : deflate_state; stream : zstrm;
  capacity : Z; compression : Z; strategy : Z
}.
Definition result := (deflate_state * ZRet)%type.
Definition model i :=
  DeflateGz.deflateParams_pm (header i) (initial i) (mkZCall nil (capacity i) (stream i))
    (compression i) (strategy i).
Definition layout := Write.layout input result.
Definition contract (L : layout) := Write.contract L model.
Definition call (L : layout) := Write.call L model.
Definition agree {I : Type} := @Write.agree _ _ I model.
