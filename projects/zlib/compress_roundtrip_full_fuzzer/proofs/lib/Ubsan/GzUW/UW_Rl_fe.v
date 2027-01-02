(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzUW.UW_Rl_fe — _tr_flush_block's entry facts for deflate_rle (U-B2 row 15,                 ,           )

    The U lineage closes _tr_flush_block only in its fb_entry form ([U/Z_defl_iface.tr_flush_block_stmtE]), so each
    flush site of deflate_rle needs [RefDeflSafeFB.fb_entry] of the state it flushes.  [rfe_ok] carries them per
    trip (the twin of             's [ftrip_fe] / [ftail_fe1] for deflate_fast): [rtrip_fe] at the trip's tally,
    [rtail_fe1] at the tail (after insert = 0), the shape of [UW_DA_Stmt.rbs_ok]; the statement's premise is
    [rle_fe d flush].  [UW_Rl_safe.rle_fe_intro] proves it from the block-function precondition. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the state the trip's tally gives (the mid-trip flush site flushes it when the symbol buffer is full) *)
Definition rtrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (rl_fill s flush) = None -> fb_entry (fst (rl_tally (rl_scan (fst (rl_fill s flush))))) 0.

(** the tail's flush sites: the last block at Z_FINISH, else a block if symbols are pending *)
Definition rtail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Fixpoint rfe_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => rtrip_fe s flush
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rfe_ok f (fst (deflate_rle_body s flush)) flush
              | LBreak => rtail_fe1 (fst (deflate_rle_body s flush)) flush
              | LRet _ => True
              end
  end.

(** [UW_DA_Stmt.deflate_rle_stmtg]'s premise, in the shape of deflate_fast_stmtg's [fast_fe d flush] *)
Definition rle_fe (d : deflate_state) (flush : Z) : Prop := rfe_ok (lz_fuel d) d flush.
