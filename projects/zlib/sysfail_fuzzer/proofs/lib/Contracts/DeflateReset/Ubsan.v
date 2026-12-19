(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateUbsan.
Import ListNotations.
Open Scope Z_scope.

Section Reset.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

Definition pc m := match m with Clear => U_DEFLATERESET | Keep => U_DEFLATERESETKEEP end.
Definition native m :=
  match m with Clear => deflateReset_stmtU rep | Keep => deflateResetKeep_stmtU rep end.

Definition pre m s :=
  let r := regs s in
  requires rep s (
  match m with
  | Clear => ArmStmtSU.prelro_cells0 (mem r) /\ ATOP <= low s /\
      (ptr s + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= ptr s)
  | Keep => ds_strstart (state s) - ds_block_start (state s) <= 2^30 /\ ds_lookahead (state s) = 0
  end).

Definition start m s :=
  at_pc (Backend.rom backend) (regs s) (Z_to_bv 64 (pc m)) (Z_to_bv 64 (ptr s)).

Definition logical s := (state s, stream s).
Definition image m : layout :=
  update rep (fun s => s) logical (start m) (pre m).

Theorem lift how : native how -> contract how (image how).
Proof.
  intro H. apply Operation.lift. intros s V.
  destruct how; unfold native in H; cbn beta iota in H.
  - unfold deflateReset_stmtU in H. apply_premises H V.
  - unfold deflateResetKeep_stmtU in H. apply_premises H V.
Qed.

Theorem lower how : contract how (image how) -> native how.
Proof.
  intro H. destruct how; unfold native; cbn beta iota; intros until ds;
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Operation.lower _ _ H (pack L HA rs lo pv z ds) facts))).
Qed.
End Reset.
