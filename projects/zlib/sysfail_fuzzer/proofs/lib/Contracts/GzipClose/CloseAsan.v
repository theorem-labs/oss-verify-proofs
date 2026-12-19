(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Asan.

Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition compress := PinnedGzipCloseA.compress resv.
Definition initialize := PinnedGzipCloseA.initialize resv.

Definition read_link : contract Read (Asan.image resv Read) :=
  Asan.lift resv Read (PinnedGzipCloseA.reader resv).
Definition reader := Asan.lower resv Read read_link.

Variables (comp : compress) (init : initialize).
Theorem verified k : contract k (Asan.image resv k).
Proof.
  destruct k.
  - apply Asan.lift. exact (PinnedGzipCloseA.close resv comp init).
  - exact read_link.
  - apply Asan.lift. exact (PinnedGzipCloseA.writer resv comp init).
Qed.

Definition close := Asan.lower resv Dispatch (verified Dispatch).
Definition writer := Asan.lower resv Write (verified Write).
End Link.
