(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Import Spec.
Open Scope Z_scope.

Definition change (i : input) (tail : Prop) :=
  let ds := initial i in let level := compression i in let mode := strategy i in
  -2^31 <= level < 2^31 /\
  -2^31 <= mode < 2^31 /\
  (ZArmsD.dslp_params_flush ds level mode = false \/
    ZArmsD.dslp_deflate_bad (header i) ds 0 (capacity i) Z_BLOCK = false) /\
  ZArmsD.dslp_params_d2 ds level mode = false /\
  ZArmsD.dslp_params_c1 ds level mode = false /\
  tail.

Definition header_ready (i : input) :=
  let g := header i in
  ds_gzhead (initial i) <> 0 ->
  (forall l, gzh_name g = Some l -> In 0 l) /\
  (forall l, gzh_comment g = Some l -> In 0 l) /\
  (forall l, gzh_extra g = Some l -> Z.land (gzh_extra_len g) 65535 <= ZIface.zlength l).
