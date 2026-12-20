(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32 Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_irwStmt A_igdStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_igdwStmt A_igdwStmtGD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals DictionaryOutput.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Shadow.
Open Scope Z_scope.

Section Dictionary.
Context {rc : runConstT}.

Definition conditions := Shadow.ready psegsAS AddrAS.img_hi AddrAS.d_fa_n AddrAS.d_environ
  (pre IGDW_STACK_A) (fun _ => True)
  (fun s a => ~ LibRepA.fp_strmA (ptr s) a /\ ~ LibRepA.fp_blksA (owners s) (LibRepA.inf_blksA (state s)) a)
  A_irwStmt.slice_okIA.

Definition post i (out : result) ms :=
  let s := base i in let r := regs s in let '(v, d) := out in
  A_irwStmt.zi_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs i) IGDW_STACK_A (mem r) v
    (fun m => stream_at s m
      /\ DictionaryOutput.returned psegsAS m (buffer i) (length_ptr i)
           (capacity i) (old_length i) v d) ms.

Definition abi : Operation.layout inflate_state result.
Proof.
  refine (Backend.bind backend base (fun i => state (base i))
    (fun i => Backend.start2 backend A_igdStmt.A_IGD (base i) (buffer i) (length_ptr i))
    (fun i => Intervals.covered (writes i)) conditions post _).
  intros i [v d] ms Post. unfold post, A_irwStmt.zi_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind inflate_state result abi
    (fun i => Cells32.pair
      (Channel.space psegsAS (buffer i) (capacity i) (old_bytes i))
      (Cells32.at32 psegsAS (length_ptr i) (old_length i))
      (Window.grant psegsAS (range (base i)) (buffer i) (capacity i)) (Window.grant psegsAS (range (base i)) (length_ptr i) 4))
    (fun i r => Resource.both
      (Cells32.at32 psegsAS (length_ptr i)
        (if fst r =? Z_OK then Z_to_bv 64 (zlength (snd r)) else old_length i))
      (Channel.prefix psegsAS (buffer i) (capacity i) (snd r))) _ _ (fun _ _ _ h => proj1 (or_comm _ _) h)).
  - intro i. Channel.resources conditions i. unfold Shadow.ready. cbn beta zeta.
    Cells32.extract
      (rw_cells psegsAS (mem (regs (base i))) (buffer i) [CB (Z.to_nat (capacity i)) (old_bytes i)])
      (rw_cells psegsAS (mem (regs (base i))) (length_ptr i) [C4 (old_length i)])
      (A_irwStmt.slice_okIA (range (base i)) (mem (regs (base i))) (buffer i) (capacity i) /\ A_irwStmt.slice_okIA (range (base i)) (mem (regs (base i))) (length_ptr i) 4).
    Cells32.apart.
  - intros i [v d] ms Post. change (post i (v, d) ms) in Post.
    unfold post, A_irwStmt.zi_retA in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. exact Post.
Defined.

Theorem lift : inflateGetDictionary_stmtA2 -> contract image.
Proof.
  intro H. apply Write.lift.
  intros i ((Rep & Pre & Apart & Access) & Car & Buf & Cap & Pos & Len
             & _ & Db & Lb & Ds & Ls & Sep & Dist & Slice & Cell).
  eapply H with (junk := old_bytes i) (jl := old_length i) (dcap := capacity i);
    [exact Rep|exact Pre|exact Apart|exact Access|exact Car|exact Buf|exact Cap|exact Pos|exact Len|
     exact Db|exact Lb|exact Ds|exact Ls|exact Sep|exact Dist|exact Slice|exact Cell].
Qed.

Theorem lower : contract image -> inflateGetDictionary_stmtA2.
Proof.
  intro H. intros until jl.
  intros Rep Pre Apart Access Car Buf Cap Pos Len
    Db Lb Ds Ls Sep Dist Slice Cell.
  Leaf.with_registers ltac:(fun rs tag k =>
    refine (Write.lower _ _ H (issue (pack RNG L HA rs lo pv z ist) dp lp dcap junk jl) _)).
  repeat first [assumption | exact I | split].
Qed.
End Dictionary.
