(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Call.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section Update.
Context {rc : runConstT}.
#[local] Abbreviation rep := ZdRepA.srep_defA.

Definition stack (i : Call.entry site) :=
  match Call.op i with
  | SetHeader _ => SETHEADER_STACK_A
  | Prime _ _ => PRIME_STACK_A
  | Tune _ _ _ _ => TUNE_STACK_A
  end.

Definition pc := Call.addresses A_DEFLATESETHEADER A_DEFLATEPRIME A_DEFLATETUNE.

Definition pre (i : Call.entry site) :=
  let s := Call.base i in
  requires (stack i) s (Call.arguments backend (handles s) i).

Definition updated s :=
  ZdDeflRepA.blk_ivlsA (owners s) (LibRepA.def_blksA (state s)).
Definition touched s := updated s ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post (i : Call.entry site) (out : result) ms :=
  let s := Call.base i in let r := regs s in let '(next, v) := out in
  ZdStmtA.zd_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (updated s) (stack i) (mem r) v
    (fun m => rep m (owners s) (handles s) (ptr s) (stream s) next) ms.

Definition image : layout.
Proof.
  refine (Backend.bind backend Call.base (Call.logical backend) (Call.start backend pc)
    (fun i => Intervals.covered (touched (Call.base i))) pre post _).
  intros i [next v] ms Post. unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Theorem lift : deflateSetHeader_stmtA -> deflatePrime_stmtA ->
  deflateTune_stmtA -> contract image.
Proof.
  intros Header Bits TuneRun. apply Operation.lift.
  intros [s [id|n v|good lazy nice chain] hp] V.
  - unfold deflateSetHeader_stmtA in Header. apply_premises Header V.
  - unfold deflatePrime_stmtA in Bits. apply_premises Bits V.
  - unfold deflateTune_stmtA in TuneRun. apply_premises TuneRun V.
Qed.

Theorem header : contract image -> deflateSetHeader_stmtA.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H
        (Call.invoke (pack RNG L HA rs lo pv z ds) (SetHeader hid) hp) facts))).
Qed.

Theorem prime : contract image -> deflatePrime_stmtA.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H
        (Call.invoke (pack RNG L HA rs lo pv z ds) (Prime bits value) 0) facts))).
Qed.

Theorem tune : contract image -> deflateTune_stmtA.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H
        (Call.invoke (pack RNG L HA rs lo pv z ds) (Tune good lazy nice chain) 0) facts))).
Qed.

End Update.
