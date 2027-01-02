(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzqStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Handle Factor Operation Continuation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require Import Spec ABI.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site unit).
#[local] Abbreviation eof := gzeof_stmtSU.
#[local] Abbreviation tell := gztell_stmtSU.

Definition pre (op : operation) (s : entry) :=
  let p := ptr s in let m := mem (regs s) in let i := values s in
  mem_inv psegsUS m /\ (p = 0 \/
    match op with
    | Eof => gzeof_cells psegsUS m p (mode i) (past i)
        /\ GzHandleSU.gz_ptrU p
    | Tell => gztell_cells psegsUS m p (mode i) (past i) (position i) (skip i)
        /\ GzHandleSU.gz_ptrU p /\ position i + skip i <= GzBoundS.GZ_OFF_MAX /\ -2^63 < position i + skip i
    end).

Definition post (op : operation) (s : entry) (v : Z) ms :=
  let r := regs s in
  exists a1 a2 a3, ms = returned (seg_rom psegsUS) r (mem r) v a1 a2
    (match op with Eof => x13 r | Tell => a3 end) (x14 r).

Definition execute (op : operation) (s : entry) :=
  let pc := match op with Eof => AddrUS.f_gzeof | Tell => AddrUS.f_gztell end in
  Continuation.step (evt psegsUS) (at_pc (seg_rom psegsUS) (regs s) (Z_to_bv 64 pc) (Z_to_bv 64 (ptr s))).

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
    (fun t => Handle.present (ptr t) (owned psegsUS op t) emp)
    (fun _ _ => emp) _ _ _).
  - intro t. Handle.expose (pre op t). unfold pre. cbv zeta.
    destruct op.
    + unfold gzeof_cells.
      let body := eval cbn [owned] in (owned psegsUS Eof t) in
      Handle.extract (ptr t) body (mem (regs t)) True.
    + unfold gztell_cells.
      let body := eval cbn [owned] in (owned psegsUS Tell t) in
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
