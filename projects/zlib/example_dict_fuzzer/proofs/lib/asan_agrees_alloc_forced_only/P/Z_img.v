(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import InitMem Zlib_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac zl_range_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells psegs m A cs);
  [ apply (InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha;
        unfold ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].
Ltac zl_relro_chunk ZS m A cs H := let N := fresh "NONE" in pose proof (proj1 ZS) as N; zl_range_chunk N m A cs H; clear N.
Ltac zl_got_chunk ZS m A cs H := let N := fresh "NONE" in pose proof (proj1 (proj2 ZS)) as N; zl_range_chunk N m A cs H; clear N.

Section Examples.
Context {CE__ : Ceiling.Ceiling} {RN__ : Rnd.RunRnd}.

End Examples.
