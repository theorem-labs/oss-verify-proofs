(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the literal's tally fills sym_buf: the loop's FLUSH_BLOCK(s, 0) *)
Definition hlit_fe (s1 : deflate_state) : Prop :=
  snd (st_lit s1) = true -> fb_entry (fst (st_lit s1)) 0.

Definition htrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (hu_fill s flush) = None -> hlit_fe (set_match_length (fst (hu_fill s flush)) 0).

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
  = (htrip_fe s flush /\ match snd (deflate_huff_body s flush) with LCont => hloop_fe f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

(** the tail: insert = 0, then FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0 *)
Definition htail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Definition htail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_fe_S : forall flush f X,
  htail_fe flush (S f) X = match snd (deflate_huff_body X flush) with
                           | LCont => htail_fe flush f (fst (deflate_huff_body X flush))
                           | LBreak => htail_fe1 (fst (deflate_huff_body X flush)) flush
                           | LRet bs => True
                           end.
Proof. intros flush f X. unfold htail_fe. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Definition huff_fe (d : deflate_state) (flush : Z) : Prop := hloop_fe (lz_fuel d) d flush /\ htail_fe flush (lz_fuel d) d.

(** block_start's range at every trip (fill_window's B premise) *)
Fixpoint hbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (deflate_huff_body s flush) with
              | LCont => hbs_ok f (fst (deflate_huff_body s flush)) flush
              | _ => True
              end
  end.

Lemma hbs_ok_S : forall f s flush,
  hbs_ok (S f) s flush
  = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (deflate_huff_body s flush) with LCont => hbs_ok f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
