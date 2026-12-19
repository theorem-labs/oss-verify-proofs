(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Share the DeflKit6, FlushPend and ReadBuf interfaces. *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2Tac MemRel DSLayout ZSLayout FillWinMem DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
Local Open Scope Z_scope.

(* One implementation bounds the whole pending buffer before copying.
   The other three bound the prefix selected by fp_len. *)
Abbreviation room PBL extent width X :=
  (let X1 := tr_flush_bits X in
   BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1
   /\ ds_pending_out X1 + extent X1 <= PBL
   /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ width /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64).

Section Output.
Variable steps : bvmap 5 word -> heap -> Prop.
Variable install : heap -> deflate_state -> Prop.
Variable regs : bvmap 5 word.
Variable clob : list reg.
Variable X : deflate_state.

Definition flush (guard : option (heap -> Prop)) (stack : bvmap 5 word -> Prop) (r : word) :=
  Tree.Result.post steps install (flush_pending X)
    (fun R M =>
      let tail := stack R /\ getr R 1 = r /\ Tree.Result.saved regs clob R in
      match guard with None => tail | Some shadow => shadow M /\ tail end).

Definition short (b : Z) (exit : bvmap 5 word -> heap -> Prop) :=
  Tree.Result.post steps install (putShortMSB X b) exit.
End Output.

Abbreviation bytes X c1 c2 :=
  (let p0 := ds_pending X in
   let pb1 := arr_set (ds_pending_buf X) p0 (wrap8 c1) in
   set_pending_buf (set_pending (set_pending_buf (set_pending X (p0 + 1)) pb1) (p0 + 2))
     (arr_set pb1 (p0 + 1) (wrap8 c2))).

Lemma put X c1 c2 : bytes X c1 c2 = put_byte (put_byte X c1) c2.
Proof.
  unfold put_byte. cbv zeta. dsred.
  replace (ds_pending X + 1 + 1) with (ds_pending X + 2) by lia. destruct X. reflexivity.
Qed.

Lemma canonical X b c1 c2 :
  c1 mod 2 ^ 8 = (b / 2 ^ 8) mod 2 ^ 8 ->
  c2 mod 2 ^ 8 = b mod 2 ^ 8 ->
  bytes X c1 c2 = putShortMSB X b.
Proof.
  intros Hi Lo. unfold putShortMSB. cbv zeta. rewrite <- put.
  rewrite Z.shiftr_div_pow2 by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !wrap8_mod, Hi, Lo, Z.mod_mod by lia. reflexivity.
Qed.

Lemma length X b : ds_pending (putShortMSB X b) = ds_pending X + 2.
Proof. unfold putShortMSB, put_byte. cbv zeta. dsred. lia. Qed.

Lemma unchanged X b :
  ds_window (putShortMSB X b) = ds_window X /\ ds_prev (putShortMSB X b) = ds_prev X /\ ds_head (putShortMSB X b) = ds_head X
  /\ ds_strm (putShortMSB X b) = ds_strm X /\ ds_w_size (putShortMSB X b) = ds_w_size X
  /\ ds_hash_size (putShortMSB X b) = ds_hash_size X /\ ds_lit_bufsize (putShortMSB X b) = ds_lit_bufsize X.
Proof. unfold putShortMSB, put_byte. cbv zeta. destruct X; repeat split; reflexivity. Qed.

Lemma stable X c1 c2 :
  ds_strm (bytes X c1 c2) = ds_strm X /\ ds_pending (bytes X c1 c2) = ds_pending X + 2
  /\ ds_strstart (bytes X c1 c2) = ds_strstart X.
Proof. cbv zeta. dsred. repeat split; first [reflexivity | lia]. Qed.
