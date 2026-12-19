(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32.
(* Modified by Theorem Labs, 2026-11: relocate ZdStmtDU to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: factor the pending output cells into the shared stream contract. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec Frame FP Mem MState Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Outputs.
Import ListNotations.
Open Scope Z_scope.

Section Pending.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
Record site := pack {
  driver : DState.dstate bptr DslZlibS.zt DslZlibS.zobj;
  owners : N -> option block; handles : Z -> option Z;
  regs : registers; low : Z; ptr : Z; pend : Z; bits : Z; stream : zstrm; state : deflate_state;
  old_pending : word; old_bits : word
}.

Definition pre s :=
  let r := regs s in let p := pend s in let b := bits s in
  rep (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  mem_inv psegsUS (mem r) /\ stk psegsUS (mem r) (low s) (bv_unsigned (x2 r)) /\
  low s + ZD_STACK_U <= bv_unsigned (x2 r) /\ bv_unsigned (x2 r) mod 16 = 0 /\
  bv_unsigned (x1 r) mod 2 = 0 /\ frm0 (fc r) /\
  rw_cells psegsUS (mem r) p [C4 (old_pending s)] /\ rw_cells psegsUS (mem r) b [C4 (old_bits s)] /\
  p mod 4 = 0 /\ b mod 4 = 0 /\
  bv_unsigned (x2 r) <= p /\ bv_unsigned (x2 r) <= b /\ (p + 4 <= b \/ b + 4 <= p) /\
  (forall a, (p <= a < p + 4 \/ b <= a < b + 4) ->
    ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (def_blks (state s)) a).

Definition outputs s := Outputs.regions (pend s) (bits s).
Definition writes s := outputs s ++ [(low s, bv_unsigned (x2 (regs s)))].
Definition cells s := Outputs.cells psegsUS (pend s) (bits s) (old_pending s) (old_bits s).

Definition post s (out : result) ms :=
  let r := regs s in let '(v, pending, count) := out in
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : heap),
    ms = MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) t0 t1 t2 (x8 r) (x9 r) (Z_to_bv 64 v)
           a1 a2 a3 a4 a5 a6 a7 (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r)
           (x24 r) (x25 r) (x26 r) (x27 r) t3 t4 t5 t6)
           (fr r) (ret_pc (x1 r)) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc' /\ -2^31 <= v < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= count < 2^31
    /\ munch (writes s) (mem r) m' /\ wmono psegsUS (mem r) m' /\ mem_inv psegsUS m'
    /\ stk psegsUS m' (low s) (bv_unsigned (x2 r)) /\ cells s v pending count m'.

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun _ => evt psegsUS) |}.
  intros s pc P Q. apply evt_mono.
Defined.

Definition abi : Operation.layout deflate_state result.
Proof.
  refine (Backend.bind backend (fun s => s) (Backend.state_at backend)
    (fun s => Backend.start2 backend U_DEFLATEPENDING s (pend s) (bits s)) (fun s => Intervals.covered (writes s)) pre post _).
  intros s [[v n] b] ms Post. unfold post in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind deflate_state result abi
    (fun i => Cells32.pair
      (Cells32.at32 psegsUS (pend i) (old_pending i))
      (Cells32.at32 psegsUS (bits i) (old_bits i))
      (emp) (emp))
    (fun i r => Resource.both
      (Cells32.at32 psegsUS (pend i) (if fst (fst r) =? Z_STREAM_ERROR then old_pending i else Z_to_bv 64 (snd (fst r))))
      (Cells32.at32 psegsUS (bits i) (if fst (fst r) =? Z_STREAM_ERROR then old_bits i else Z_to_bv 64 (snd r)))) _ _ (fun _ _ _ h => h)).
  - intro i. Channel.resources pre i.
    Cells32.extract
      (rw_cells psegsUS (mem (regs i)) (pend i) [C4 (old_pending i)])
      (rw_cells psegsUS (mem (regs i)) (bits i) [C4 (old_bits i)])
      (True /\ True).
    Cells32.apart.
  - intros i [[v n] b] ms Post. change (post i ((v, n), b) ms) in Post.
    unfold post in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. exact Post.
Defined.

Theorem lift : deflatePending_stmtU rep -> contract image.
Proof.
  intro H. apply Write.lift. intros s V.
  unfold deflatePending_stmtU in H. apply_premises (H (driver s)) V.
Qed.

Theorem lower : contract image -> deflatePending_stmtU rep.
Proof.
  intro H. intros until jb.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H (pack d L HA rs lo pv pendc bitsc z ds jp jb) facts))).
Qed.
End Pending.
