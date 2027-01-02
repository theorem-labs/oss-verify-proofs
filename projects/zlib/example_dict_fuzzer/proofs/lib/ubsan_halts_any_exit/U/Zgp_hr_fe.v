(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay RefDeflFast6 RefDeflSafeFB DeflateSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition htally_fe (s1 : deflate_state) : Prop :=
  snd (hf_tally s1) = true -> fb_entry (fst (hf_tally s1)) 0.

Definition htrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (hf_fill s flush) = None -> htally_fe (fst (hf_fill s flush)).

Fixpoint hloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => htrip_fe s flush
           /\ match snd (hf_body s flush) with
              | LCont => hloop_fe f (fst (hf_body s flush)) flush
              | _ => True
              end
  end.

Lemma hloop_fe_S : forall f s flush,
  hloop_fe (S f) s flush = (htrip_fe s flush /\ match snd (hf_body s flush) with LCont => hloop_fe f (fst (hf_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition htail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Definition htail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => htail_fe1 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_fe_S : forall flush f X,
  htail_fe flush (S f) X = match snd (hf_body X flush) with
                           | LCont => htail_fe flush f (fst (hf_body X flush))
                           | LBreak => htail_fe1 (fst (hf_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold htail_fe. cbn [deflate_huff_loop]. rewrite hf_body_eq.
  destruct (hf_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition huff_fe (d : deflate_state) (flush : Z) : Prop := hloop_fe (lz_fuel d) d flush /\ htail_fe flush (lz_fuel d) d.

Fixpoint hbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (hf_body s flush) with
              | LCont => hbs_ok f (fst (hf_body s flush)) flush
              | _ => True
              end
  end.

Lemma hbs_ok_S : forall f s flush,
  hbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (hf_body s flush) with LCont => hbs_ok f (fst (hf_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition rtally_fe (s2 : deflate_state) : Prop :=
  snd (rl_tally s2) = true -> fb_entry (fst (rl_tally s2)) 0.

Definition rtrip_fe (s : deflate_state) (flush : Z) : Prop :=
  snd (rl_fill s flush) = None -> rtally_fe (rl_run (fst (rl_fill s flush))).

Fixpoint rloop_fe (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => rtrip_fe s flush
           /\ match snd (rl_body s flush) with
              | LCont => rloop_fe f (fst (rl_body s flush)) flush
              | _ => True
              end
  end.

Lemma rloop_fe_S : forall f s flush,
  rloop_fe (S f) s flush = (rtrip_fe s flush /\ match snd (rl_body s flush) with LCont => rloop_fe f (fst (rl_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition rtail_fe1 (s1 : deflate_state) (flush : Z) : Prop :=
  (flush = Z_FINISH -> fb_entry (set_insert s1 0) 1) /\ (flush <> Z_FINISH -> ds_sym_next s1 <> 0 -> fb_entry (set_insert s1 0) 0).

Definition rtail_fe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => rtail_fe1 (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_fe_S : forall flush f X,
  rtail_fe flush (S f) X = match snd (rl_body X flush) with
                           | LCont => rtail_fe flush f (fst (rl_body X flush))
                           | LBreak => rtail_fe1 (fst (rl_body X flush)) flush
                           | LRet bs => True
                           end.
Proof.
  intros flush f X. unfold rtail_fe. cbn [deflate_rle_loop]. rewrite rl_body_eq.
  destruct (rl_body X flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Definition rle_fe (d : deflate_state) (flush : Z) : Prop := rloop_fe (lz_fuel d) d flush /\ rtail_fe flush (lz_fuel d) d.

Fixpoint rbs_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => True
  | S f => (- 2 ^ 62 <= ds_block_start s < 2 ^ 62)
           /\ match snd (rl_body s flush) with
              | LCont => rbs_ok f (fst (rl_body s flush)) flush
              | _ => True
              end
  end.

Lemma rbs_ok_S : forall f s flush,
  rbs_ok (S f) s flush = ((- 2 ^ 62 <= ds_block_start s < 2 ^ 62) /\ match snd (rl_body s flush) with LCont => rbs_ok f (fst (rl_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.
