(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zl_dparams_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 26 of its 66 lines of code are new or changed and 21 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZU_CFG_TABLE : Z := 0x30c60.
Definition ZU_DEFLATE_STORED : Z := 0x215ac.
Definition ZU_DEFLATE_FAST : Z := 0x227fc.
Definition ZU_DEFLATE_SLOW : Z := 0x22fa0.

Definition cfunc_addrU (l : Z) : Z :=
  if l =? 0 then ZU_DEFLATE_STORED else if l <=? 3 then ZU_DEFLATE_FAST else ZU_DEFLATE_SLOW.

Lemma cfunc_addrU_eqb : forall a b, (cfunc_addrU a =? cfunc_addrU b) = (cfunc_id a =? cfunc_id b).
Proof.
  intros a b. unfold cfunc_addrU, cfunc_id, ZU_DEFLATE_STORED, ZU_DEFLATE_FAST, ZU_DEFLATE_SLOW.
  destruct (a =? 0); [| destruct (a <=? 3)]; (destruct (b =? 0); [| destruct (b <=? 3)]); reflexivity.
Qed.

Lemma cfunc_addrU_cases : forall l,
  cfunc_addrU l = ZU_DEFLATE_STORED \/ cfunc_addrU l = ZU_DEFLATE_FAST \/ cfunc_addrU l = ZU_DEFLATE_SLOW.
Proof. intros l. unfold cfunc_addrU. destruct (l =? 0); [tauto|]. destruct (l <=? 3); tauto. Qed.

(** A word of the (never written) relro range reads as the image's bytes *)
Local Ltac relro_cell8 RC b v :=
  let cs := constr:([C8 (wz v)]) in
  apply (InitMem.rw_cells_recast usegs _ b [CB 8 (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 usegs _ b (cells_bytes cs));
    [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].

Lemma cfgU_func : forall m l, relro_clean m -> 0 <= l <= 9 ->
  rw_cells usegs m (ZU_CFG_TABLE + 16 * l + 8) [C8 (wz (cfunc_addrU l))].
Proof.
  intros m l RC Hl. unfold relro_clean, RELRO_LO, RELRO_HI in RC.
  unfold ZU_CFG_TABLE, cfunc_addrU, ZU_DEFLATE_STORED, ZU_DEFLATE_FAST, ZU_DEFLATE_SLOW.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]];
    cbn [Z.mul Z.add Z.eqb Z.leb Pos.mul Pos.add Pos.eqb Pos.leb Pos.compare Pos.compare_cont];
  lazymatch goal with |- rw_cells _ _ ?b [C8 (wz ?v)] => relro_cell8 RC b v end.
Qed.

(** A row of configuration_table: good_length, max_lazy, nice_length, max_chain (ush each) *)
Definition cfg_row_cellsU (l : Z) : list cell :=
  let '(good, lazy, nice, chain) := configuration_table l in [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)].

Local Ltac relro_cell_row RC b cs :=
  apply (InitMem.rw_cells_recast usegs _ b [CB 8 (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 usegs _ b (cells_bytes cs));
    [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].

Lemma cfgU_row : forall m l, relro_clean m -> 0 <= l <= 9 -> rw_cells usegs m (ZU_CFG_TABLE + 16 * l) (cfg_row_cellsU l).
Proof.
  intros m l RC Hl. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold ZU_CFG_TABLE, cfg_row_cellsU.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [configuration_table Z.mul Z.add Pos.mul Pos.add];
  lazymatch goal with |- rw_cells _ _ ?b ?cs => relro_cell_row RC b cs end.
Qed.

(** The level change keeps the stream *)
Lemma strm_slide_hashU : forall s, ds_strm (slide_hash s) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_clear_hashU : forall s, ds_strm (clear_hash s) = ds_strm s. Proof. reflexivity. Qed.

Lemma dparams_strmU : forall s level strategy, ds_strm (set_strategy (dparams_set_level s level) strategy) = ds_strm s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.
