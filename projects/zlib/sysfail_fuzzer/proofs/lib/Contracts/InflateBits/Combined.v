(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_irwStmt A_primeStmt A_leafStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iprwStmt ZiPureStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Combined.
Open Scope Z_scope.

Section Interface.
Context {rc : runConstT}.

Definition mark_post s (v : Z) ms :=
  let r := regs s in
  -2^63 <= v < 2^63 /\
  zi_retLA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) nil ILEAF_STACK_A (mem r) v (stream_at s) ms.

Definition mark_image : mark_layout.
Proof.
  refine (ABI.mark_image backend A_leafStmt.A_IMK (pre ILEAF_STACK_A)
    (fun s => (fun w => low s <= bv_unsigned w < bv_unsigned (x2 (regs s)))) mark_post _).
  intros s v ms [_ Post]. unfold zi_retLA in Post.
  Operation.expose_memory Post ms. intros addr Out.
  match goal with H : munch _ _ _ |- _ => exact (H addr (conj Out I)) end.
Defined.

Theorem mark_lift : inflateMark_stmtA -> mark mark_image.
Proof.
  intro H. apply Operation.lift. intros s (Rep & Pre & Apart & Access).
  eapply H; [exact Rep|exact Pre|exact Apart|exact Access].
Qed.

Theorem mark_lower : mark mark_image -> inflateMark_stmtA.
Proof.
  intro H. intros until ist. intros Rep Pre Apart Access.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Operation.lower _ _ H (pack RNG L HA rs lo pv z ist)
    (conj Rep (conj Pre (conj Apart Access))))).
Qed.

Definition prime_post s (out : result) ms :=
  let '(next, v) := out in
  let r := regs s in
  A_irwStmt.zi_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (A_irwStmt.strm_ivlsIA (owners s) (ptr s) (state s)) IPR_STACK_A (mem r) v
    (fun m => ZiRepA.srep_infA m (owners s) (handles s) (ptr s) (stream s) next) ms.

Definition writes s :=
  A_irwStmt.strm_ivlsIA (owners s) (ptr s) (state s) ++ ((low s, bv_unsigned (x2 (regs s))) :: nil).

Definition prime_image : prime_layout.
Proof.
  refine (ABI.prime_image backend A_primeStmt.A_IPR (pre IPR_STACK_A)
    (fun s => (fun w => ~ outside (writes s) (bv_unsigned w))) prime_post _).
  intros s [next v] ms Post. unfold prime_post, A_irwStmt.zi_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. intros addr Out.
  match goal with |- ?l = ?r =>
  destruct (decide (l = r)) as [E|E]; [exact E|] end.
  exfalso. apply Out. intro O. apply E.
  match goal with H : munch _ _ _ |- _ => exact (H addr O) end.
Defined.

Theorem prime_lift : inflatePrime_stmtA -> prime prime_image.
Proof.
  intro H. apply Operation.lift. intros s ((Rep & Pre & Apart & Access) & B & D).
  eapply H; [exact Rep|exact Pre|exact Apart|exact Access|exact B|exact D].
Qed.

Theorem prime_lower : prime prime_image -> inflatePrime_stmtA.
Proof.
  intro H. intros until ist. intros Rep Pre Apart Access B D.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Operation.lower _ _ H (ABI.issue (pack RNG L HA rs lo pv z ist) bits value)
    (conj (conj Rep (conj Pre (conj Apart Access))) (conj B D)))).
Qed.

End Interface.
