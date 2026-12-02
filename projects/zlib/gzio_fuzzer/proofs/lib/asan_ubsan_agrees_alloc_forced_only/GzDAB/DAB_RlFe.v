(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfFe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the tally (after the fill and the run scan) fills sym_buf: the loop's FLUSH_BLOCK(s, 0) *)
Definition rtrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (rl_fill s flush) = None ->
  snd (rl_tally (rl_scan (fst (rl_fill s flush)))) = true -> fb_entry (fst (rl_tally (rl_scan (fst (rl_fill s flush))))) 0.

Fixpoint rloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => rtrip_fe s flush
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rloop_fe f (fst (deflate_rle_body s flush)) flush
              | _ => True
              end
  end.

Lemma rloop_fe_S : forall f s flush,
  rloop_fe (S f) s flush
  = (rtrip_fe s flush /\ match snd (deflate_rle_body s flush) with LCont => rloop_fe f (fst (deflate_rle_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

(** the tail (deflate_huff's): insert = 0, then FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0 *)
Definition rtail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_fe_S : forall flush f X,
  rtail_fe flush (S f) X = match snd (deflate_rle_body X flush) with
                           | LCont => rtail_fe flush f (fst (deflate_rle_body X flush))
                           | LBreak => htail_fe1 (fst (deflate_rle_body X flush)) flush
                           | LRet bs => True
                           end.
Proof. intros flush f X. unfold rtail_fe. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Definition rle_fe (d : deflate_state) (flush : Z) : Prop := rloop_fe (lz_fuel d) d flush /\ rtail_fe flush (lz_fuel d) d.

(** block_start's range at every trip (fill_window's B premise) *)
Fixpoint rbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (deflate_rle_body s flush) with
              | LCont => rbs_ok f (fst (deflate_rle_body s flush)) flush
              | _ => True
              end
  end.

Lemma rbs_ok_S : forall f s flush,
  rbs_ok (S f) s flush
  = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (deflate_rle_body s flush) with LCont => rbs_ok f (fst (deflate_rle_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
