(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
Import ListNotations.
Open Scope Z_scope.

Section Mutate.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

Record site := pack {
  owners : N -> option block; handles : Z -> option Z; regs : registers;
  low : Z; ptr : Z; stream : zstrm; state : deflate_state
}.

Definition requires s (tail : Prop) :=
  let r := regs s in
  rep (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  zd_pre (mem r) (low s) (x2 r) (x1 r) (fc r) /\
  stk_apart (owners s) (ptr s) (state s) (low s) (x2 r) /\
  tail.

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun _ => evt psegsUS) |}.
  intros s pc0 P Q. apply evt_mono.
Defined.

Definition blocks s :=
  strm_ivls (owners s) (ptr s) (state s).
Definition writes s := blocks s ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post s (out : deflate_state * ZRet) ms :=
  let r := regs s in let '(next, zr) := out in
  zd_ret (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (blocks s)
    (mem r) (zr_rc zr)
    (fun m => rep m (owners s) (handles s) (ptr s) (zr_strm zr) next) ms.

Definition update {A I : Type} (base : I -> site) (logical : I -> A)
    (start : I -> machine_state) (pre : I -> Prop) : Operation.layout A (deflate_state * ZRet).
Proof.
  refine (Backend.bind backend base logical start
    (fun i => Intervals.covered (writes (base i))) pre (fun i => (post (base i))) _).
  intros i [next zr] ms Post. unfold post, zd_ret in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

End Mutate.
