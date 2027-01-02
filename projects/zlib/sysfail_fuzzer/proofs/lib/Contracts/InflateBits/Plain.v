(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateBits Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Plain.
Open Scope Z_scope.

Section Interface.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Definition mark_post s (v : Z) ms :=
  let r := regs s in
  -2^63 <= v < 2^63 /\
  zi_pure_post_e rep X_none (process s) (blocks s) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (fr r) (owners s) (handles s) (ptr s) (low s) (aux s) (mem r) (err s) v (stream s) (state s) ms.

Definition mark_image : mark_layout.
Proof.
  refine (ABI.mark_image backend P_INFLATEMARK_ (pre rep)
    (fun s => Preserve.footprint (rclient_addr (blocks s) (bv_unsigned (x2 (regs s)))) X_none) mark_post _).
  intros s v ms [_ Post]. unfold zi_pure_post_e in Post.
  Operation.expose_memory Post ms. Direct.frame_client.
Defined.

Theorem mark_lift : inflateMark_stmtP_e rep -> mark mark_image.
Proof.
  intro H. apply Operation.lift. intros s V.
  eapply H. exact V.
Qed.

Theorem mark_lower : mark mark_image -> inflateMark_stmtP_e rep.
Proof.
  intro H. intros until ist. intro V.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Operation.lower _ _ H (pack st LB L HA rs errv lo ab pv z ist) V)).
Qed.

Definition prime_post s (out : result) ms :=
  let '(next, v) := out in
  let r := regs s in
  -2^31 <= v < 2^31 /\
  zi_pure_post_e rep (X_state (owners s) (state s)) (process s) (blocks s) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (fr r) (owners s) (handles s) (ptr s) (low s) (aux s) (mem r) (err s) v (stream s) next ms.

Definition prime_image : prime_layout.
Proof.
  refine (ABI.prime_image backend P_INFLATEPRIME_ (pre rep)
    (fun s => Preserve.footprint (rclient_addr (blocks s) (bv_unsigned (x2 (regs s)))) (X_state (owners s) (state s))) prime_post _).
  intros s [next v] ms [_ Post]. unfold zi_pure_post_e in Post.
  Operation.expose_memory Post ms. Direct.frame_client.
Defined.

Theorem prime_lift : inflatePrime_stmtP_e rep -> prime prime_image.
Proof.
  intro H. apply Operation.lift. intros s (V & B & D).
  eapply H; [exact V|exact B|exact D].
Qed.

Theorem prime_lower : prime prime_image -> inflatePrime_stmtP_e rep.
Proof.
  intro H. intros until ist. intros V B D.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Operation.lower _ _ H (ABI.issue (pack st LB L HA rs errv lo ab pv z ist) bits value)
    (conj V (conj B D)))).
Qed.

End Interface.
