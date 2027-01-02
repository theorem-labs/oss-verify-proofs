(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require CloseMismatchSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require Import Spec Site.

Definition native := CloseMismatchSpecAU.call.
Definition pre (reader : bool) (s : site footprint) : Prop.
Proof.
  let ty := at_arguments (native reader) (r s, mem (r s), ptr s, data s, low s) in read_pre ty.
Defined.

Definition image (reader : bool) :=
  shadow psegsAUS (if reader then AddrAUS.f_gzclose_r else AddrAUS.f_gzclose_w) reader (pre reader).

Theorem lift reader : native reader -> contract (image reader).
Proof.
  intro Run. apply Operation.lift. intros s Valid. hnf in Run. apply_premises Run Valid.
Qed.

Theorem lower reader : contract (image reader) -> native reader.
Proof.
  intro H. intros until lo. pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H (here rs p lo RNG) facts))).
Qed.
