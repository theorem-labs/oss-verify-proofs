(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/BOBB/Zg_fast_fe.v from live:BOBB/Zg_fast_fe.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition ftally_fe (s3 : deflate_state) : Prop :=
  snd (st_tally s3) = true -> fb_entry (fst (st_tally s3)) 0.

Definition ftrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (st_fill s flush) = None ->
  let s1 := fst (st_fill s flush) in ftally_fe (st_match (fst (st_hash s1)) (snd (st_hash s1))).

Fixpoint floop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => ftrip_fe s flush
           /\ match snd (st_body s flush) with
              | LCont => floop_fe f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma floop_fe_S : forall f s flush,
  floop_fe (S f) s flush = (ftrip_fe s flush /\ match snd (st_body s flush) with LCont => floop_fe f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition ftail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (tail_st s1) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (tail_st s1) 0).

Definition ftail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_fast_loop f X flush) with Some _ => True | None => ftail_fe1 (fst (deflate_fast_loop f X flush)) flush end.

Lemma ftail_fe_S : forall flush f X,
  ftail_fe flush (S f) X = match snd (st_body X flush) with
                           | LCont => ftail_fe flush f (fst (st_body X flush))
                           | LBreak => ftail_fe1 (fst (st_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold ftail_fe. cbn [deflate_fast_loop]. rewrite deflate_fast_body_eq.
  destruct (st_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition fast_fe (d : deflate_state) (flush : Z) : Prop := floop_fe (lz_fuel d) d flush /\ ftail_fe flush (lz_fuel d) d.

Fixpoint fbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (st_body s flush) with
              | LCont => fbs_ok f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma fbs_ok_S : forall f s flush,
  fbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (st_body s flush) with LCont => fbs_ok f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
