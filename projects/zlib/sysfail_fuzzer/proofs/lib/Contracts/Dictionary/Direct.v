(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32.
(* Modified by Theorem Labs, 2026-11: relocate ZiStmtDP to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiStmtDU to the zlib scripted driver library. *)
(* Modified by Theorem Labs, 2026-12: share the dictionary call interface over direct image layouts. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec Frame FP Mem Cells Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Spec.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DirectSite.
Open Scope Z_scope.

Section Dictionary.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Variable segs : list Segment.
Variable pc errno aux_cell stream_size : Z.
Variable entry : site -> Prop.
Variable occupied : site -> Z -> Prop.
Variable aux_ok : heap -> Z -> Prop.

Record invocation := issue {
  base : site; buffer : Z; length_ptr : Z; old_bytes : list byte; old_length : word
}.

Definition ready i :=
  let s := base i in let r := regs s in
  let dict := buffer i in let dlp := length_ptr i in
  entry s /\ rw_cells segs (mem r) dict [CB (Z.to_nat 32768) (old_bytes i)] /\
  0 < dict /\ (dict + 32768 <= errno \/ errno + 4 <= dict) /\
  (dict + 32768 <= aux_cell \/ aux_cell + 8 <= dict) /\ dict + 32768 <= low s /\
  rw_cells segs (mem r) dlp [C4 (old_length i)] /\ dlp mod 4 = 0 /\ dlp + 4 <= aux s /\
  bv_unsigned (x2 r) <= dlp /\ (dlp + 4 <= dict \/ dict + 32768 <= dlp) /\
  (dict + 32768 <= ptr s \/ ptr s + stream_size <= dict) /\
  (dlp + 4 <= ptr s \/ ptr s + stream_size <= dlp) /\
  (forall a, occupied s a -> ~ (dict <= a < dict + 32768)) /\
  is_whave (state s) <= 32768.

Definition writes i :=
  let s := base i in
  [(buffer i, buffer i + 32768); (length_ptr i, length_ptr i + 4); (low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in let r := regs s in let '(v, d) := out in
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : heap),
    ms = MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) t0 t1 t2 (x8 r) (x9 r) (Z_to_bv 64 v)
           a1 a2 a3 a4 a5 a6 a7 (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r)
           (x24 r) (x25 r) (x26 r) (x27 r) t3 t4 t5 t6)
           (fr r) (ret_pc (x1 r)) fc' None m' (seg_rom segs)
    /\ frm0 fc' /\ -2^31 <= v < 2^31 /\ Forall (fun b => 0 <= b < 256) d /\ zlength d <= 32768
    /\ munch (writes i) (mem r) m' /\ wmono segs (mem r) m'
    /\ mem_inv segs m' /\ stk segs m' (low s) (bv_unsigned (x2 r))
    /\ rw_cells segs m' errno [C4 (err s)] /\ aux_ok m' (aux s)
    /\ rw_cells segs m' (buffer i) [CB (Z.to_nat 32768) (to_bytes d ++ skipn (length d) (old_bytes i))]
    /\ rw_cells segs m' (length_ptr i) [C4 (if v =? Z_OK then Z_to_bv 64 (zlength d) else old_length i)]
    /\ rep m' (owners s) (handles s) (ptr s) (stream s) (state s).

Definition execute i Q := let s := base i in evt segs Q (at_args (seg_rom segs) (regs s)
  (Z_to_bv 64 pc) (Z_to_bv 64 (ptr s))
  (Z_to_bv 64 (buffer i)) (Z_to_bv 64 (length_ptr i)) (x13 (regs s))).

Definition abi : Operation.layout inflate_state result.
Proof.
  refine {| Operation.context := invocation; Operation.argument := fun i => state (base i);
    Operation.memory := fun i => mem (regs (base i)); Operation.scratch := fun i => Intervals.covered (writes i);
    Operation.valid := ready; Operation.run := execute; Operation.returns := post |}.
  - intros s P Q. apply evt_mono.
  - intros i [v d] ms Post. unfold post in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind inflate_state result abi
    (fun i => Cells32.pair
      (Channel.space segs (buffer i) 32768 (old_bytes i))
      (Cells32.at32 segs (length_ptr i) (old_length i))
      (emp) (emp))
    (fun i r => Resource.both
      (Cells32.at32 segs (length_ptr i)
        (if fst r =? Z_OK then Z_to_bv 64 (zlength (snd r)) else old_length i))
      (Channel.space segs (buffer i) 32768 (to_bytes (snd r) ++ skipn (length (snd r)) (old_bytes i)))) _ _ (fun _ _ _ h => proj1 (or_comm _ _) h)).
  - intro i. Channel.resources ready i.
    Cells32.extract
      (rw_cells segs (mem (regs (base i))) (buffer i) [CB (Z.to_nat 32768) (old_bytes i)])
      (rw_cells segs (mem (regs (base i))) (length_ptr i) [C4 (old_length i)])
      (True /\ True).
    Cells32.apart.
  - intros i [v d] ms Post. change (post i (v, d) ms) in Post.
    unfold post in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms.
    match goal with L : rw_cells _ _ (length_ptr i) _, D : rw_cells _ _ (buffer i) _ |- _ => exact (conj L D) end.
Defined.

End Dictionary.
