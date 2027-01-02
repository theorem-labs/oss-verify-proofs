(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzqStmtPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf LeafStore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Continuation Write Factor OptionalCell.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipError Require Import Spec ABI.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
#[local] Abbreviation entry := (site unit).
#[local] Abbreviation native := gzerror_stmtPS.

Definition pre (s : entry) :=
  let p := file s in let q := output s in let m := mem (regs s) in
  mem_inv psegsS m /\
  (p = 0 \/ (gzerror_cells psegsS m p (kind s) (err s) (msg s)
  )) /\
  (q = 0 \/ (0 < q /\ q + 4 <= 2 ^ 64 /\
    (exists w, rw_cells psegsS m q [C4 w]) /\ (q + 4 <= p \/ p + 248 <= q))).

Definition post (s : entry) (v : result) ms :=
  let r := regs s in let q := output s in
  exists n a b c, ms = returned r (seg_rom psegsS) n
    (encode s AddrPS.a_gzerror_1 AddrPS.a_gzerror_2 (fst v)) a b c (x14 r) (x15 r) (x16 r) /\
  direct psegsS (mem r) n q (snd v).

Definition execute (s : entry) :=
  Continuation.step (evt psegsS) (start s (seg_rom psegsS) AddrPS.f_gzerror).

Definition abi : Operation.layout request result.
Proof.
  refine {| Operation.context := entry; Operation.argument := argument; Operation.memory := fun s => mem (regs s);
    Operation.scratch := fun s => cell (output s);
    Operation.valid := pre; Operation.run := execute; Operation.returns := post |}.
  - intros s P Q. unfold execute. apply Continuation.mono.
  - intros s v ms (n & a & b & c & -> & H). exact (direct_frame _ _ _ _ _ H).
Defined.

Definition image : layout.
Proof.
  refine (Write.bind _ _ abi
    (fun s => OptionalCell.supplied psegsS (output s) emp)
    (fun s v => OptionalCell.stored psegsS (output s) (snd v)) _ _ _).
  - intro s. lazymatch goal with |- Factor.factor _ ?X => change (Factor.factor (pre s) X) end.
    unfold pre. cbn beta iota zeta.
    OptionalCell.extract psegsS (mem (regs s)) (output s) True.
  - intros s [msg [z|]] ms (n & a & b & c & -> & H).
    + exact (fun _ => proj1 H).
    + exact I.
  - intros s v x. apply OptionalCell.contained.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Write.lift. intros s (Inv & File & Out).
  change (execute s (post s (model (argument s)))). unfold post. rewrite value, write.
  intros Q K. eapply (Run Q _ _ (kind s) (err s) (msg s)); [exact Inv|exact File|exact Out| |].
  - intros a b c D. apply K. exists (mem (regs s)), a, b, c. split; [reflexivity|].
    change (stores s = false) in D. rewrite D. reflexivity.
  - intros n a b c D C M W I. apply K. exists n, a, b, c. split; [reflexivity|].
    change (stores s = true) in D. rewrite D. exact (conj C (conj M (conj W I))).
Qed.

Theorem lower : contract image -> native.
Proof.
  intros H. intros until x31. intros Inv File Out Skip Store.
  Leaf.with_registers ltac:(fun r tag k => pose (s := pack r p q mode err msg tt)).
  refine (Write.lower _ _ H s (conj Inv (conj File Out)) Q _).
  intros ms (n & a & b & c & -> & Facts). unfold direct in Facts. rewrite value. rewrite write in Facts.
  destruct (stores s) eqn:D.
  - destruct Facts as (C & M & W & I). exact (Store n a b c D C M W I).
  - subst n. exact (Skip a b c D).
Qed.
End Direct.
