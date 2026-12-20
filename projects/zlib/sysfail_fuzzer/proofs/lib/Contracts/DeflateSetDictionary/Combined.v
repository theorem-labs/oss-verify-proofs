(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section Install.
Context {rc : runConstT}.

Record entry := invoke {
  base : site; buffer : Z; dictionary : list Z
}.

Definition pre i :=
  let s := base i in let r := regs s in
  let dp := buffer i in let d := dictionary i in
  requires ZdStmtA.SD_STACK_A s (
    Ck6aStmt.ck_tabs_shz0 (mem r) /\
    bytes_at psegsAUS (mem r) dp (Stdio.to_bytes d) /\ Forall (fun b => 0 <= b < 256) d /\
    zlength d < 2^31 /\ 0 < dp /\ (dp + zlength d <= low s \/ bv_unsigned (x2 r) <= dp) /\
    (forall a, dp - 1 <= a < dp + zlength d ->
      ~ LibRepA.fp_strmA (ptr s) a /\ ~ LibRepA.fp_blksA (owners s) (LibRepA.def_blksA (state s)) a) /\
    ZdStmtA.slice_okA (range s) (mem r) dp (Z.max 1 (zlength d))).

Definition logical i := (state (base i), stream (base i), dictionary i).
Definition start i :=
  Backend.start2 backend ZdStmtA.A_DEFLATESETDICTIONARY (base i) (buffer i) (zlength (dictionary i)).
Definition abi := update ZdStmtA.SD_STACK_A base logical start pre.

Definition image : layout.
Proof.
  refine (Borrow.Build_layout values (Ports.operation abi model) (buffer)
    (fun s => Window.interpret psegsAUS (range (base s))
      (fun p _ => p) (fun _ n => Z.max 1 n)) _).
  intro s. Channel.resources pre s. unfold requires. cbn beta zeta.
  Borrow.extract psegsAUS (mem (regs (base s))) (buffer s) (dictionary s)
    (ZdStmtA.slice_okA (range (base s)) (mem (regs (base s))) (buffer s) (Z.max 1 (zlength (dictionary s)))).
Defined.

Theorem lift : ZdStmtA.deflateSetDictionary_stmtA -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold ZdStmtA.deflateSetDictionary_stmtA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> ZdStmtA.deflateSetDictionary_stmtA.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H (invoke (pack RNG L HA rs lo pv z ds) dp d) facts))).
Qed.
End Install.
