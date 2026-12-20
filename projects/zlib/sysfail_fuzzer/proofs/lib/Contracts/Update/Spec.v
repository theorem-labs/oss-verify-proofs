(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

Inductive command :=
| SetHeader (id : Z)
| Prime (bits value : Z)
| Tune (good lazy nice chain : Z).

Definition input := (deflate_state * command)%type.
Definition result := (deflate_state * Z)%type.
Definition model (i : input) :=
  match snd i with
  | SetHeader id => DeflateApi2.deflateSetHeader_m (fst i) id
  | Prime bits value => Api14.deflatePrime14_m (fst i) bits value
  | Tune good lazy nice chain => DeflateApi2.deflateTune_m (fst i) good lazy nice chain
  end.

Definition layout := Operation.layout input result.
Definition contract (L : layout) := Operation.contract L model.
Definition call (L : layout) := Operation.call L model.
Definition agree {I : Type} := @Operation.agree _ _ model I.
