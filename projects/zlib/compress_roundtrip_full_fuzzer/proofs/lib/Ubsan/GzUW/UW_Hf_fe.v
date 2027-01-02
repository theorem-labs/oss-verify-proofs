(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzUW.UW_Hf_fe — fb_entry at deflate_huff's flush sites (U-B2 row 15, port-design-2,           )

    U's _tr_flush_block statement [U.Z_defl_iface.tr_flush_block_stmtE] asks [fb_entry s last] (Z/RefDeflSafeFB) at
    the call; plain's [tr_flush_block_stmt] does not close on U (UBSan's signed checks on the tree frequencies).  As
    U's fast arm carries [U.Zg_fast_fe.fast_fe], deflate_huff's statement carries these facts at its flush sites:
    [htrip_fe] at the in-loop flush (where GzDA.DA_Model's [huff_trip_ok] has its [flush_ok]) and [htail_fe1] at the
    tail's (where [hr_tail_ok] has its).  Definitions only (no image), so the statement file can import it. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the in-loop flush (FBA): after the fill and the literal's tally, when the symbol buffer is full *)
Definition htrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (hu_fill s flush) = None ->
  let s1 := set_match_length (fst (hu_fill s flush)) 0 in
  snd (st_lit s1) = true -> fb_entry (fst (st_lit s1)) 0.

Fixpoint hloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => htrip_fe s flush
           /\ match snd (deflate_huff_body s flush) with
              | LCont => hloop_fe f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

Lemma hloop_fe_S : forall f s flush,
  hloop_fe (S f) s flush
  = (htrip_fe s flush
     /\ match snd (deflate_huff_body s flush) with LCont => hloop_fe f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

(** the tail's flushes (FBB with last = 1 at Z_FINISH, FBC with last = 0 when symbols are pending), on the state
    after insert = 0 *)
Definition htail_fe1 (s : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s 0) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> fb_entry (set_insert s 0) 0).

Definition htail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_fe_S : forall flush f X,
  htail_fe flush (S f) X = match snd (deflate_huff_body X flush) with
                           | LCont => htail_fe flush f (fst (deflate_huff_body X flush))
                           | LBreak => htail_fe1 (fst (deflate_huff_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold htail_fe. cbn [deflate_huff_loop].
  destruct (deflate_huff_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition huff_fe (d : deflate_state) (flush : Z) : Prop := hloop_fe (lz_fuel d) d flush /\ htail_fe flush (lz_fuel d) d.
