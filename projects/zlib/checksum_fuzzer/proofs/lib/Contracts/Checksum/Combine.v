(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Framework Require Import Spatial.
Open Scope Z_scope.

Inductive operation := Adler | Crc | Generate | ApplyOp.
Record request := { left_sum : Z; right_sum : Z; parameter : Z }.

Definition result op q :=
  let x := left_sum q in let y := right_sum q in let z := parameter q in
  match op with
  | Adler => CkModel.adler32_combine_model x y z
  | Crc => CkModel.crc32_combine x y z
  | Generate => CkModel.crc32_combine_gen z
  | ApplyOp => CkModel.crc32_combine_op x y z
  end.

Definition contract op (M : machine request Z) := implements M (result op).

Lemma compose x y z :
  result Crc (Build_request x y z) =
  result ApplyOp (Build_request x y (result Generate (Build_request 0 0 z))).
Proof. reflexivity. Qed.
