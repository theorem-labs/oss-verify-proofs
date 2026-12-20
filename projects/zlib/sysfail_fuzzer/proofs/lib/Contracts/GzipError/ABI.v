(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Import Spec.
Open Scope Z_scope.

Record site (T : Type) := pack {
  regs : registers; file : Z; output : Z; kind : Z; err : Z; msg : Z; extra : T
}.
Arguments pack {T} _ _ _ _ _ _ _.
Arguments regs {T} _.
Arguments file {T} _.
Arguments output {T} _.
Arguments kind {T} _.
Arguments err {T} _.
Arguments msg {T} _.
Arguments extra {T} _.

Section ABI.
Context {T : Type} (s : site T).
Definition argument := inputs (negb (file s =? 0)) (kind s) (err s)
  (negb (msg s =? 0)) (negb (output s =? 0)).

Definition encode oom empty (v : message) :=
  match v with Null => 0 | OutOfMemory => oom | Empty => empty | Current => msg s end.
Definition stores := gzerror_stores (file s) (kind s) (output s).

Lemma value oom empty :
  encode oom empty (fst (model argument)) =
  gzerror_ret oom empty (file s) (kind s) (err s) (msg s).
Proof.
  unfold model, argument. cbn [present mode code has_message wants_code]. unfold gzerror_ret, gz_mode_ok.
  destruct (file s =? 0), ((kind s =? GZ_READ) || (kind s =? GZ_WRITE))%bool, (err s =? -4), (msg s =? 0); reflexivity.
Qed.

Lemma write : snd (model argument) = if stores then Some (err s) else None.
Proof.
  unfold model, argument. cbn [present mode code has_message wants_code]. unfold stores, gzerror_stores, gz_mode_ok.
  destruct (file s =? 0), ((kind s =? GZ_READ) || (kind s =? GZ_WRITE))%bool, (output s =? 0); reflexivity.
Qed.

Definition start rom pc := at_args rom (regs s) (Z_to_bv 64 pc)
  (Z_to_bv 64 (file s)) (Z_to_bv 64 (output s)) (x12 (regs s)) (x13 (regs s)).
End ABI.
