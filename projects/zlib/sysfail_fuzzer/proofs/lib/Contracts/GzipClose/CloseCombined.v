(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Combined.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition compress := PinnedGzipCloseAU.compress resv.
Definition initialize := PinnedGzipCloseAU.initialize resv.

Definition read_link : contract Read (Combined.image resv Read) :=
  Combined.lift resv Read (PinnedGzipCloseAU.reader resv).
Definition reader := Combined.lower resv Read read_link.

Variables (comp : compress) (init : initialize).
Theorem verified k : contract k (Combined.image resv k).
Proof.
  destruct k.
  - apply Combined.lift. exact (PinnedGzipCloseAU.close resv comp init).
  - exact read_link.
  - apply Combined.lift. exact (PinnedGzipCloseAU.writer resv comp init).
Qed.

Definition close := Combined.lower resv Dispatch (verified Dispatch).
Definition writer := Combined.lower resv Write (verified Write).
End Link.
