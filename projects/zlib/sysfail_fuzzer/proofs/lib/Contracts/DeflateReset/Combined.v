(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
Import ListNotations.
Open Scope Z_scope.

Section Reset.
Context {rc : runConstT}.
Definition stack m := match m with Clear => RESET_STACK_A | Keep => RESETKEEP_STACK_A end.
Definition pc m := match m with Clear => A_DEFLATERESET | Keep => A_DEFLATERESETKEEP end.
Definition native m :=
  match m with Clear => deflateReset_stmtA | Keep => deflateResetKeep_stmtA end.

Definition pre m s :=
  let r := regs s in
  requires (stack m) s (
  match m with
  | Clear => DeflPremA.dcfg_okA (mem r)
  | Keep => ds_strstart (state s) - ds_block_start (state s) <= 2^30 /\ ds_lookahead (state s) = 0
  end).

Definition start m s :=
  at_pc (Backend.rom backend) (regs s) (Z_to_bv 64 (pc m)) (Z_to_bv 64 (ptr s)).

Definition logical s := (state s, stream s).
Definition image m : layout :=
  update (stack m) (fun s => s) logical (start m) (pre m).

Theorem lift how : native how -> contract how (image how).
Proof.
  intro H. apply Operation.lift. intros s V.
  destruct how; unfold native in H; cbn beta iota in H.
  - unfold deflateReset_stmtA in H. apply_premises H V.
  - unfold deflateResetKeep_stmtA in H. apply_premises H V.
Qed.

Theorem lower how : contract how (image how) -> native how.
Proof.
  intro H. destruct how; unfold native; cbn beta iota; intros until ds;
    pack_premises ltac:(fun facts =>
      Leaf.with_registers ltac:(fun rs tag k =>
        exact (Operation.lower _ _ H (pack RNG L HA rs lo pv z ds) facts))).
Qed.
End Reset.
