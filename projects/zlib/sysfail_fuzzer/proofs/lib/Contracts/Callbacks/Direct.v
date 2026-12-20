(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.

(* Each direct allocator supplies the same equality on client cells
   alongside a guarantee about its own memory view. *)
Ltac frame_client :=
  apply Preserve.preserve;
  let a := fresh "addr" in let bound := fresh "bound" in
  let client := fresh "client" in let outside := fresh "outside" in
  intros a bound client outside;
  match goal with
  | H : _ |- _ => exact (proj1 (H a bound client outside))
  end.
