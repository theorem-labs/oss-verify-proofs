(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzBufferS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Resource Handle OptionalCell Conditional.
Open Scope Z_scope.

Record site (T : Type) := pack {
  regs : registers; file : Z; kind : Z; current : Z; amount : Z; extra : T
}.
Arguments pack {T} _ _ _ _ _ _.
Arguments regs {T} _.
Arguments file {T} _.
Arguments kind {T} _.
Arguments current {T} _.
Arguments amount {T} _.
Arguments extra {T} _.

Definition write v := match v with Refused _ => None | Accepted z => Some z end.
Section Call.
Context {T : Type} (t : site T).
Definition argument := inputs (negb (file t =? 0)) (kind t) (current t) (amount t).
Definition stores := gzbuffer_stores (file t) (kind t) (current t) (amount t).
Lemma route : model argument =
  if stores then Accepted (gzbuffer_want (amount t))
  else Refused (gzbuffer_ret (file t) (kind t) (current t) (amount t)).
Proof.
  unfold model, argument, stores, gzbuffer_stores, gzbuffer_ret. cbn [present mode size wanted].
  destruct (file t =? 0); reflexivity.
Qed.
End Call.

Definition owned {T} segs (t : site T) :=
  let p := file t in
  Resource.both (Handle.fields segs (p + 24) [C4 (Z_to_bv 64 (kind t))])
    (Resource.both (Handle.fields segs (p + 40) [C4 (Z_to_bv 64 (current t))])
      (OptionalCell.slot segs (p + 44))).

Definition updated {T} segs (t : site T) v :=
  match v with
  | Refused _ => emp
  | Accepted z => Conditional.when (file t <> 0)
                    (Handle.fields segs (file t + 44) [C4 (Z_to_bv 64 z)])
  end.

Lemma contained {T} segs (t : site T) watch v x :
  support (updated segs t v) x ->
  support (Resource.payload (Handle.present (file t) (owned segs t) watch)) x.
Proof.
  destruct v; [contradiction|].
  intros [P X]. exact (conj P (or_intror (or_intror X))).
Qed.
