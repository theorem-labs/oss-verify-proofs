(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.InitMem
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz RefDeflateInitLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).

Definition Z_CFG_TABLEG : Z := 0x2c630.

Definition cfg_faddr (lv : Z) : Z := if lv =? 0 then 0x188f4 else if lv <=? 3 then 0x19b44 else 0x1a2e8.

Ltac cfg_row :=
  lazymatch goal with |- rw_cells _ ?m ?a ?cs0 =>
    let cs := fresh "cs" in pose (cs := cs0); change (rw_cells usegs m a cs);
    apply (InitMem.rw_cells_recast usegs m a [CB 16 (cells_bytes cs)] cs);
    [ apply (InitMem.rw_cells_image0 usegs m a (cells_bytes cs));
      [ intros x Hx; match goal with RC : _ |- _ => apply RC end; change (Z.of_nat (length (cells_bytes cs))) with 16 in Hx; lia
      | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 16; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  end.

Lemma configG_relro : forall m lv, relro_clean m -> 0 <= lv <= 9 ->
  rw_cells usegs m (Z_CFG_TABLEG + 16 * lv)
    [C2 (wq (cfg_good lv)); C2 (wq (cfg_lazy lv)); C2 (wq (cfg_nice lv)); C2 (wq (cfg_chain lv)); C8 (wq (cfg_faddr lv))].
Proof.
  intros m lv RC H. unfold Z_CFG_TABLEG. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn; cfg_row.
Qed.
