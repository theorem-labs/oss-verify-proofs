(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Length.

Inductive operation := Version | Flags.
Inductive answer := Text (bytes : list Z) | Number (value : Z).

Definition meaning op :=
  match op with
  | Version => Text ZApiMisc.zlibVersion_m
  | Flags => Number ZApiMisc.zlibCompileFlags_m
  end.

Definition info (api : operation -> machine unit answer) :=
  forall op, implements (api op) (fun _ => meaning op).

Definition valid := Length.short.
Definition bound (M : machine Z Z) := implements M Deflate.compressBound_m.

Definition size := Length.size.
