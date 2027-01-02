(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
Import ListNotations.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Resource Handle.
Open Scope Z_scope.

Record site (T : Type) := pack {
  regs : registers; ptr : Z; values : stream; extra : T
}.
Arguments pack {T} _ _ _ _.
Arguments regs {T} _.
Arguments ptr {T} _.
Arguments values {T} _.
Arguments extra {T} _.

Definition argument {T} (s : site T) : request :=
  if ptr s =? 0 then None else Some (values s).

Lemma eof_value {T} (s : site T) :
  model Eof (argument s) = GzqLeaf.gzeof_val (ptr s) (mode (values s)) (past (values s)).
Proof. unfold argument, GzqLeaf.gzeof_val. destruct (ptr s =? 0); reflexivity. Qed.

Lemma tell_value {T} (s : site T) :
  model Tell (argument s) = GzqLeaf.gztell_val (ptr s) (mode (values s)) (past (values s))
    (position (values s)) (skip (values s)).
Proof.
  unfold argument, GzqLeaf.gztell_val. destruct (ptr s =? 0); [reflexivity|].
  cbn [model]. unfold GzqLeaf.gz_mode_ok. destruct ((_ =? _) || (_ =? _))%bool; reflexivity.
Qed.

Definition returned (rom : heap) (r : registers) (m : heap) (v : Z) a1 a2 a3 a4 :=
  MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) (x5 r) (x6 r) (x7 r) (x8 r) (x9 r) (Z_to_bv 64 v)
    a1 a2 a3 a4 (x15 r) (x16 r) (x17 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (x28 r) (x29 r) (x30 r) (x31 r))
    (fr r) (ret_pc (x1 r)) (fc r) None m rom.

Definition owned {T} segs op (s : site T) :=
  let p := ptr s in let i := values s in
  let core := Resource.both (Handle.fields segs (p + 24) [C4 (Z_to_bv 64 (mode i))])
                (Handle.fields segs (p + 92) [C4 (Z_to_bv 64 (past i))]) in
  match op with
  | Eof => core
  | Tell =>
    Resource.both (Handle.fields segs (p + 16) [C8 (Z_to_bv 64 (position i))])
      (Resource.both core (Handle.fields segs (p + 112) [C8 (Z_to_bv 64 (skip i))]))
  end.
