(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 2 of its 61 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzDP/DP_Kit.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 2dbeb8300a899e93392579f6f0df18ec *)
                                                  
(** * GzDP.DP_Kit: deflateParams' reads of configuration_table on gzio_fuzzer's issued image
(* reloc_lits: moved to the unpatched link (inv3) *)

    The source's [P.Zl_dparams_kit] (example_large) at gzio's addresses.  deflate.c's text sits 0x24a0 above
    example_large's (deflateParams 0x16c50 -> 0x19090, deflate 0x16e2c -> 0x1927c, slide_hash 0x17e3c -> 0x1a2dc,
    deflate_stored/fast/slow likewise; the instructions are identical but for the auipc pairs of
    configuration_table and the deflateStateCheck bitmask, and the jal to memset), and configuration_table moves
    0x29108 -> 0x2cb18 (inside the kit's [RELRO_LO, RELRO_HI)). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_defl_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZL_CFG_TABLE : Z := 0x2d570.
Definition ZL_DEFLATE_STORED : Z := 0x1a814.
Definition ZL_DEFLATE_FAST : Z := 0x1b9bc.
Definition ZL_DEFLATE_SLOW : Z := 0x1c044.

Definition cfunc_addr (l : Z) : Z :=
  if l =? 0 then ZL_DEFLATE_STORED else if l <=? 3 then ZL_DEFLATE_FAST else ZL_DEFLATE_SLOW.

Lemma cfunc_addr_eqb : forall a b, (cfunc_addr a =? cfunc_addr b) = (cfunc_id a =? cfunc_id b).
Proof.
  intros a b. unfold cfunc_addr, cfunc_id, ZL_DEFLATE_STORED, ZL_DEFLATE_FAST, ZL_DEFLATE_SLOW.
  destruct (a =? 0); [| destruct (a <=? 3)]; (destruct (b =? 0); [| destruct (b <=? 3)]); reflexivity.
Qed.

Lemma cfunc_addr_cases : forall l, cfunc_addr l = ZL_DEFLATE_STORED \/ cfunc_addr l = ZL_DEFLATE_FAST \/ cfunc_addr l = ZL_DEFLATE_SLOW.
Proof. intros l. unfold cfunc_addr. destruct (l =? 0); [tauto|]. destruct (l <=? 3); tauto. Qed.

(** A word of the (never written) relro range reads as the image's bytes *)
Local Ltac relro_cell8 RC b v :=
  let cs := constr:([C8 (wz v)]) in
  apply (InitMem.rw_cells_recast psegs _ b [CB 8 (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 psegs _ b (cells_bytes cs));
    [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].

Lemma cfgL_func : forall m l, relro_clean m -> 0 <= l <= 9 -> rw_cells psegs m (ZL_CFG_TABLE + 16 * l + 8) [C8 (wz (cfunc_addr l))].
Proof.
  intros m l RC Hl. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold ZL_CFG_TABLE, cfunc_addr, ZL_DEFLATE_STORED, ZL_DEFLATE_FAST, ZL_DEFLATE_SLOW.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [Z.mul Z.add Z.eqb Z.leb Pos.mul Pos.add Pos.eqb Pos.leb Pos.compare Pos.compare_cont];
  lazymatch goal with |- rw_cells _ _ ?b [C8 (wz ?v)] => relro_cell8 RC b v end.
Qed.

(** A row of configuration_table: good_length, max_lazy, nice_length, max_chain (ush each) *)
Definition cfg_row_cells (l : Z) : list cell :=
  let '(good, lazy, nice, chain) := configuration_table l in [C2 (wz good); C2 (wz lazy); C2 (wz nice); C2 (wz chain)].

Local Ltac relro_cell_row RC b cs :=
  apply (InitMem.rw_cells_recast psegs _ b [CB 8 (cells_bytes cs)] cs);
  [ apply (InitMem.rw_cells_image0 psegs _ b (cells_bytes cs));
    [ intros x Hx; apply RC; change (Z.of_nat (length (cells_bytes cs))) with 8 in Hx; lia
    | vm_compute; reflexivity | lia | change (Z.of_nat (length (cells_bytes cs))) with 8; lia ]
  | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ].

Lemma cfgL_row : forall m l, relro_clean m -> 0 <= l <= 9 -> rw_cells psegs m (ZL_CFG_TABLE + 16 * l) (cfg_row_cells l).
Proof.
  intros m l RC Hl. unfold relro_clean, RELRO_LO, RELRO_HI in RC. unfold ZL_CFG_TABLE, cfg_row_cells.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [configuration_table Z.mul Z.add Pos.mul Pos.add];
  lazymatch goal with |- rw_cells _ _ ?b ?cs => relro_cell_row RC b cs end.
Qed.

(** The level change keeps the stream *)
Lemma strm_slide_hash : forall s, ds_strm (slide_hash s) = ds_strm s. Proof. reflexivity. Qed.
Lemma strm_clear_hash : forall s, ds_strm (clear_hash s) = ds_strm s. Proof. reflexivity. Qed.

Lemma dparams_strm : forall s level strategy, ds_strm (set_strategy (dparams_set_level s level) strategy) = ds_strm s.
Proof.
  intros s level strategy. unfold dparams_set_level.
  destruct (configuration_table level) as [[[good lazy] nice] chain].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [destruct (ds_matches s =? 1)|]; reflexivity.
Qed.
