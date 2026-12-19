(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Resource Reader.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Import Spec.

Record layout := {
  context : Type;
  memory : context -> heap;
  writes : context -> region;
  setup : context -> input -> Prop;
  interpret : context -> Resource.interpretation;
  result : context -> Z -> heap -> Prop
}.

Section Interface.
Variable L : layout.
Definition block s q := Resource.points_to (interpret L s) (pointer q) (contents q).
Definition abi := Reader.machine (memory L) (writes L) (setup L) block (result L).
Definition lift := Reader.lift (memory L) (writes L) (setup L) block (result L).
Definition call := Reader.call (memory L) (writes L) (setup L) block (result L).
Definition run := Reader.run (memory L) (writes L) (setup L) block (result L).
End Interface.
