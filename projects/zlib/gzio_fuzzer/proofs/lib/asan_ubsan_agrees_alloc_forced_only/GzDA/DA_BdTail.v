(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zg_defl_blocks.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 29 of its 48 lines of code are new or changed and 237 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/DA_BdTail.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 64c63671e0d4c5cd893a32083411bfed *)
                                                  
(** * GzDA.DA_BdTail: the end of deflate()'s block_done arm, 0x1a110 to the avail_out test
(* reloc_lits: moved to the unpatched link (inv3) *)

    flush_pending(strm), then [if (strm->avail_out == 0) { s->last_flush = -1; return Z_OK; }]: every flush's
    block_done arm ([DA_Model.bd_st]) ends here.  Taken from the tail of [P.Zg_defl_blocks.defl_bstate]'s
    Z_BLOCK arm, for any state. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_model
  Z_slow_kit Z_defl_model Z_defl_kit Z_flushpend Z_defl_arms Zg_defl_iface Zg_defl_blocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel
  FillWinModel DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section BDTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma bd_tail : forall (Q : machine_state -> Prop) (X2 : deflate_state)
    (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me X2 m -> 0 <= cs_avail_out (ds_strm X2) < 2^31 -> fp_ok X2 -> ds_lit_bufsize X2 = 16384 ->
  Box (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat ->
  0 <= cs_avail_out (ds_strm (flush_pending X2)) < 2^31 ->
  (cs_avail_out (ds_strm (flush_pending X2)) = 0 -> DKE L rest0 lo r F fc me Q (wz 0) (set_last_flush (flush_pending X2) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending X2)) <> 0 -> DK L flush rest0 lo r F fc me Q 0x1a50c (flush_pending X2)) ->
  evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                  F (wz 0x1a4f4) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros DI RAO FPOK LBS ROOMF RAOF KB0 KB1.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  pose proof DI as (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  zstep. call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ exact DR. } 1:{ exact DOUT. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. below_close. }
  1:{ exact IO. } 1:{ exact FPOK. } 1:{ rewrite LBS. reflexivity. } 1:{ exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
  name_mem mD.
  lazymatch goal with H : stk psegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
  lazymatch goal with H : DREP mD L _ |- _ => rename H into DRF end.
  lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
  assert (DIF : DINV L rest0 lo r me (flush_pending X2) mD).
  { split; [exact DRF|]. split; [exact DOF|]. split; [exact ROOMF|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  pose proof DRF as [ZSF _]. open_zs ZSF.
  zs. zs. zs. zstep. if_cases KA1; zify_cond KA1; rewrite ?unsigned_lit in KA1 by lia.
  - rewrite KA1. eapply (defl_lf0 L flush inp rest0 lo r F fc me CTX Q (flush_pending X2)); [exact DIF| exact (KB0 KA1)].
  - unfold DK, deflR in KB1. eapply (KB1 ltac:(lia)). exact DIF.
Qed.
End BDTAIL.
