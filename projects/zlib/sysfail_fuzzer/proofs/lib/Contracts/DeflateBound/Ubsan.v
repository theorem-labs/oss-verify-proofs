(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ZdStmtDU to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: factor the compression bound into the shared stream contract. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec Frame FP Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals Unsigned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.

Section Bound.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
Variable table : heap -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

Record site := pack {
  driver : DState.dstate bptr DslZlibS.zt DslZlibS.zobj;
  owners : N -> option block; handles : Z -> option Z; arena : list block; world : DslZlibS.zt;
  regs : registers; low : Z; ptr : Z; size : Z; stream : zstrm; state : deflate_state
}.

Definition lookup s := DslZlib.hd_lookup (DslZlibS.zt_heads (world s)) (ds_gzhead (state s)).
Definition pre s :=
  let r := regs s in
  rep (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  table (mem r) (world s) (arena s) (handles s) /\
  (ds_gzhead (state s) <> 0 ->
    (forall l, gzh_name (lookup s) = Some l -> In 0 l) /\
    (forall l, gzh_comment (lookup s) = Some l -> In 0 l)) /\
  mem_inv psegsUS (mem r) /\ stk psegsUS (mem r) (low s) (bv_unsigned (x2 r)) /\
  low s + ZD_STACK_U <= bv_unsigned (x2 r) /\ bv_unsigned (x2 r) mod 16 = 0 /\
  bv_unsigned (x1 r) mod 2 = 0 /\ frm0 (fc r) /\ 0 <= size s < 2^32.

Definition writes s := [(low s, bv_unsigned (x2 (regs s)))].

Definition post s :=
  let r := regs s in
  Unsigned.post (seg_rom psegsUS) r (writes s) (fun m' =>
    wmono psegsUS (mem r) m' /\ mem_inv psegsUS m' /\ stk psegsUS m' (low s) (bv_unsigned (x2 r))).

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun _ => evt psegsUS) |}.
  intros s pc P Q. apply evt_mono.
Defined.

Definition native_at (pc : Z) : Prop.
Proof. relocate (deflateBound_stmtU rep table) U_DEFLATEBOUND pc. Defined.

Definition image_at (pc : Z) : layout.
Proof.
  refine (Backend.bind backend (fun s => s) (fun s => args (lookup s) (state s) (size s))
    (fun s => Backend.start1 backend pc s (size s)) (fun s => Intervals.covered (writes s)) pre post _).
  intros s v ms Post. exact (Unsigned.preserve _ _ _ _ _ _ Post).
Defined.

Definition image := image_at U_DEFLATEBOUND.
Definition wide := image_at AddrUS.f_deflateBound_z.

Theorem lift_at pc : native_at pc -> contract (image_at pc).
Proof.
  intro H. apply Operation.lift. intros s V.
  hnf in H. apply_premises (H (driver s)) V.
Qed.

Definition lift : deflateBound_stmtU rep table -> contract image := lift_at U_DEFLATEBOUND.

Theorem lower : contract image -> deflateBound_stmtU rep table.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H (pack d L HA LA t rs lo pv slen z ds) facts))).
Qed.
End Bound.
