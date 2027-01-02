(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5-carry r2 (unit-d): P/Z_img.v, source md5                                  *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac zl_range_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells psegs m A cs);
  [ apply (ubsan_halts.P.InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (ubsan_halts.P.InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha;
        unfold ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].
Ltac zl_relro_chunk ZS m A cs H := let N := fresh "NONE" in pose proof (proj1 ZS) as N; zl_range_chunk N m A cs H; clear N.
Ltac zl_got_chunk ZS m A cs H := let N := fresh "NONE" in pose proof (proj1 (proj2 ZS)) as N; zl_range_chunk N m A cs H; clear N.

Section Examples.
Context {CE__ : Ceiling.Ceiling} {RN__ : Rnd.RunRnd}.

(* zlib 1.4: zcalloc / zcfree are file-static; inflateInit_ takes their addresses pc-relative (auipc), so no
   GOT slot is read and the 1.3.1 lemma got_zcalloc_cells (slots         /        ) is gone. *)
End Examples.
