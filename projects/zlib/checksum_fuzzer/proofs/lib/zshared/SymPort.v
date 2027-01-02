(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: StrwF.cur_mem_addr with the instruction word read from the code hypothesis instead of the image, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StrwF.v (lines 56-65: cur_mem_addr), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   1 comment is reworded. *)
(* SymPort.v (shared walk): helpers for writing a walk of one build as a shared walk.
   Library tactics other than the stepper also read the instruction at the goal's pc, by vm_compute of fetch_word
   on the image; at a symbolic pc over a symbolic image that vm_compute does not terminate in useful time.  A
   shared walk redefines each one it uses (Local) with the word read from the code hypothesis instead:
   - sym_word CA: the word at the goal's pc [a + k] (or [a + k + d]) from [CA : code_at segs a (fill a l)];
   - sym_cur_mem_addr CA: StrwF.cur_mem_addr (the address of the load or store at the pc) with that word. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF StrwF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt SharedWalkSteps.
Import CodeAt SharedWalkSteps.SymStep2.
Import ListNotations.
Open Scope Z_scope.

Ltac sym_word CA :=
  lazymatch goal with |- evtF ?segs _ _ (MS _ _ (Z_to_bv 64 ?e) _ _ _ _) =>
    lazymatch type of CA with code_at segs ?a (fill ?a ?l0) =>
      let l := eval hnf in l0 in
      let k := lazymatch e with
               | (a + ?k + ?d)%Z => eval vm_compute in (k + d)%Z
               | (a + ?k)%Z => k
               | a => constr:(0%Z)
               end in
      let i := eval vm_compute in (Z.to_nat (k / 4)) in
      let it := nth_item i l in
      let wz := eval cbv beta iota delta [item_word] in (item_word a k it) in
      constr:(Z_to_bv 32 wz)
    end
  end.

Ltac sym_cur_mem_addr CA :=
  let w := sym_word CA in
  let d := eval vm_compute in (decode_any w) in
  lazymatch d with
  | Some (Load _ _ _ ?rs ?imm, _) =>
      let rz := eval vm_compute in (bv_unsigned rs) in
      let immz := eval vm_compute in (bv_signed imm) in
      let REG := reg_val rz in anorm REG immz
  | Some (Store _ ?rs _ ?imm, _) =>
      let rz := eval vm_compute in (bv_unsigned rs) in
      let immz := eval vm_compute in (bv_signed imm) in
      let REG := reg_val rz in anorm REG immz
  end.
