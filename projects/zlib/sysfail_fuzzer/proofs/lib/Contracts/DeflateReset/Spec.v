(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.

Definition input := (deflate_state * zstrm)%type.
Definition result := (deflate_state * ZRet)%type.
Inductive mode := Clear | Keep.
Definition model m (i : input) :=
  match m with
  | Clear => Api14.deflateReset14_m (fst i) (mkZCall nil 0 (snd i))
  | Keep => Api14.deflateResetKeep14_m (fst i) (mkZCall nil 0 (snd i))
  end.
Definition layout := Operation.layout input result.
Definition contract m (L : layout) := Operation.contract L (model m).
Definition call m (L : layout) := Operation.call L (model m).
Definition agree m {I : Type} := @Operation.agree _ _ (model m) I.
