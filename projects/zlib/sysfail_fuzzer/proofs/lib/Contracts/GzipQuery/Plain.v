(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Import Spec ABI.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site unit).
#[local] Abbreviation eof := gzeof_stmtPS.
#[local] Abbreviation tell := gztell_stmtPS.

Definition pre (op : operation) (s : entry) :=
  let p := ptr s in let m := mem (regs s) in let i := values s in
  mem_inv psegsS m /\ (p = 0 \/
    match op with
    | Eof => gzeof_cells psegsS m p (mode i) (past i)
    | Tell => gztell_cells psegsS m p (mode i) (past i) (position i) (skip i)
    end).

Definition post (op : operation) (s : entry) (v : Z) ms :=
  let r := regs s in
  exists a1 a2 a3, ms = returned (seg_rom psegsS) r (mem r) v a1 a2
    (match op with Eof => x13 r | Tell => a3 end) (x14 r).

Definition execute (op : operation) (s : entry) :=
  let pc := match op with Eof => AddrPS.f_gzeof | Tell => AddrPS.f_gztell end in
  Continuation.step (evt psegsS) (at_pc (seg_rom psegsS) (regs s) (Z_to_bv 64 pc) (Z_to_bv 64 (ptr s))).

Definition machine (op : operation) : Operation.layout request Z.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun _ _ => False; Operation.valid := pre op; Operation.run := execute op;
    Operation.returns := post op |}.
  - intros s P Q. apply Continuation.mono.
  - intros s v ms (a & b & c & ->) w _. reflexivity.
Defined.

Definition image (op : operation) : layout.
Proof.
  refine (Write.bind _ _ (machine op)
    (fun t => Handle.present (ptr t) (owned psegsS op t) emp)
    (fun _ _ => emp) _ _ _).
  - intro t. Handle.expose (pre op t). unfold pre. cbv zeta.
    destruct op.
    + unfold gzeof_cells.
      let body := eval cbn [owned] in (owned psegsS Eof t) in
      Handle.extract (ptr t) body (mem (regs t)) True.
    + unfold gztell_cells.
      let body := eval cbn [owned] in (owned psegsS Tell t) in
      Handle.extract (ptr t) body (mem (regs t)) True.
  - intros. exact I.
  - intros t v x H. contradiction.
Defined.

Theorem lift : eof -> tell -> forall op, contract (image op) op.
Proof.
  intros E T op. apply Write.lift. intros s [Inv Cells].
  change (execute op s (post op s (model op (argument s)))).
  destruct op.
  - rewrite eof_value. intros Q K. eapply (E Q _ (mode (values s)) (past (values s))); [exact Inv|exact Cells|].
    intros a b. apply K. exists a, b, a. reflexivity.
  - rewrite tell_value. intros Q K. eapply (T Q _ (mode (values s)) (past (values s))
      (position (values s)) (skip (values s))); [exact Inv|exact Cells|].
    intros a b c. apply K. exists a, b, c. reflexivity.
Qed.

Theorem lower_eof : contract (image Eof) Eof -> eof.
Proof.
  intros H. intros until x31. intros Inv Cells K.
  Leaf.with_registers ltac:(fun r tag k =>
    refine (Write.lower _ _ H (pack r p (fields mode past 0 0) tt) (conj Inv Cells) Q _)).
  intros ms (a & b & c & ->). rewrite eof_value. exact (K a b).
Qed.

Theorem lower_tell : contract (image Tell) Tell -> tell.
Proof.
  intros H. intros until x31. intros Inv Cells K.
  Leaf.with_registers ltac:(fun r tag k =>
    refine (Write.lower _ _ H (pack r p (fields mode past pos skip) tt) (conj Inv Cells) Q _)).
  intros ms (a & b & c & ->). rewrite tell_value. exact (K a b c).
Qed.
End Direct.
