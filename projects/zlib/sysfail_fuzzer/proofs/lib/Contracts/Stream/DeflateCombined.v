(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
Import ListNotations.
Open Scope Z_scope.

Section Mutate.
Context {rc : runConstT}.
#[local] Abbreviation block := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation rep := ZdRepA.srep_defA.

Record site := pack {
  range : footprint;
  owners : N -> option block; handles : Z -> option Z; regs : registers;
  low : Z; ptr : Z; stream : zstrm; state : deflate_state
}.

Definition requires (budget : Z) s (tail : Prop) :=
  let r := regs s in
  rep (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  ZdStmtA.zd_preA (mem r) (low s) (x2 r) (x1 r) (fc r) budget /\
  ZdStmtA.stk_apartA (owners s) (ptr s) (state s) (low s) (x2 r) /\
  ZdStmtA.zd_fpA (range s) (mem r) (owners s) (ptr s) (state s) (x2 r) budget /\
  tail.

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsAUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun s => evtF psegsAUS (range s)) |}.
  intros s pc0 P Q. apply evtF_mono.
Defined.

Definition blocks s :=
  ZdStmtA.strm_ivlsA (owners s) (ptr s) (state s).
Definition writes s := blocks s ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post (budget : Z) s (out : deflate_state * ZRet) ms :=
  let r := regs s in let '(next, zr) := out in
  ZdStmtA.zd_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (blocks s)
    budget
    (mem r) (zr_rc zr)
    (fun m => rep m (owners s) (handles s) (ptr s) (zr_strm zr) next) ms.

Definition update {A I : Type} (budget : Z) (base : I -> site) (logical : I -> A)
    (start : I -> machine_state) (pre : I -> Prop) : Operation.layout A (deflate_state * ZRet).
Proof.
  refine (Backend.bind backend base logical start
    (fun i => Intervals.covered (writes (base i))) pre (fun i => (post budget (base i))) _).
  intros i [next zr] ms Post. unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

End Mutate.
