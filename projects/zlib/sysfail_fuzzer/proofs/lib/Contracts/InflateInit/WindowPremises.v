(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.

(* Both shadow ABIs put the conditional free before the version check.
   The contract groups it with the window range, after the common facts. *)
Ltac pack_window k :=
  let rec collect finish :=
    lazymatch goal with
    | |- (_ -> _) -> _ =>
        let free := fresh "free" in intro free;
        pack_premises_using ltac:(fun len => uconstr:(conj free len)) finish
    | |- _ -> _ =>
        let h := fresh "premise" in intro h;
        let next tail := let pair := uconstr:(conj h tail) in finish pair in collect next
    end in collect k.
