(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

Definition mark_layout := Operation.layout inflate_state Z.
Definition mark (L : mark_layout) := Operation.contract L InflateApi2.inflateMark_m.
Definition mark_call (L : mark_layout) := Operation.call L InflateApi2.inflateMark_m.
Definition mark_agree {I : Type} := @Operation.agree _ _ InflateApi2.inflateMark_m I.

Record input := args { initial : inflate_state; bits : Z; value : Z }.
Definition result := (inflate_state * Z)%type.
Definition model i := InflateApi2.inflatePrime_m (initial i) (bits i) (value i).
Definition prime_layout := Operation.layout input result.
Definition prime (L : prime_layout) := Operation.contract L model.
Definition prime_call (L : prime_layout) := Operation.call L model.
Definition prime_agree {I : Type} := @Operation.agree _ _ model I.
