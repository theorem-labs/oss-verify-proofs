(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Export Combine.
Open Scope Z_scope.

Definition arguments op (a b c : word) q :=
  let x := left_sum q in let y := right_sum q in let z := parameter q in
  match op with
  | Generate => a = Z_to_bv 64 z /\ 0 <= z < 2^63
  | _ => a = Z_to_bv 64 x /\ b = Z_to_bv 64 y /\ c = Z_to_bv 64 z /\
         0 <= x < (match op with Adler => 2^64 | _ => 2^32 end) /\
         0 <= y < 2^64 /\
         match op with
         | ApplyOp => 0 <= z < 2^64 /\ z mod 2^32 <> 0
         | _ => 0 <= z < 2^63
         end
  end.
