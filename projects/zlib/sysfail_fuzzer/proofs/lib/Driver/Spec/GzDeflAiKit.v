(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFw DeflInvFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require FlushBlockModel.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Abbreviation AI s := (cs_avail_in (ds_strm s)).

 
Lemma ai_keeps : FlushBlockModel.keeps (fun s => AI s) true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma ai_cset_data_type : forall st v, cs_avail_in (cset_data_type st v) = cs_avail_in st.
Proof. intros st v. destruct st; reflexivity. Qed.

Lemma ai_tfb : forall s buf len last, AI (tr_flush_block s buf len last) = AI s.
Proof.
  intros s buf len last. rewrite (FlushBlockModel.k_tr_flush_block (fun x => AI x) ai_keeps).
  unfold FlushBlockModel.tfb_X0. destruct (_ && _); [| reflexivity].
  rewrite <- (ai_cset_data_type (ds_strm s) (detect_data_type s)). destruct s; reflexivity.
Qed.

Lemma ai_tr_flush_bits : forall s, AI (tr_flush_bits s) = AI s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short, put_byte.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct s; reflexivity.
Qed.

Lemma ai_flush_pending : forall s, AI (flush_pending s) = AI s.
Proof.
  intros s. unfold flush_pending. cbv zeta. rewrite <- (ai_tr_flush_bits s).
  set (t := tr_flush_bits s).
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    destruct t; cbn; repeat match goal with c : cstrm |- _ => destruct c end; reflexivity.
Qed.

Lemma ai_set_block_start : forall s v, AI (set_block_start s v) = AI s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma ai_fbo : forall s last, AI (flush_block_only s last) = AI s.
Proof.
  intros s last. unfold flush_block_only. cbv zeta. rewrite ai_flush_pending, ai_set_block_start, ai_tfb. reflexivity.
Qed.

Lemma ai_flush_block : forall s last, AI (fst (flush_block s last)) = AI s.
Proof.
  intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply ai_fbo.
Qed.

Lemma ai_tail : forall s flush, AI (fst (deflate_tail s flush)) = AI s.
Proof.
  intros s flush. unfold deflate_tail.
  destruct (flush =? Z_FINISH).
  - pose proof (ai_flush_block s 1) as E. destruct (flush_block s 1) as [s1 [bs|]]; cbn [fst] in E |- *;
      [destruct (_ || _); exact E | exact E].
  - destruct (negb (ds_sym_next s =? 0)).
    + pose proof (ai_flush_block s 0) as E. destruct (flush_block s 0) as [s1 [bs|]]; cbn [fst] in E |- *; exact E.
    + reflexivity.
Qed.

Lemma ai_set_insert : forall s v, AI (set_insert s v) = AI s.
Proof. intros s v. destruct s; reflexivity. Qed.

 
Lemma fw_break_ai : forall (ws hs PBL ILEN OCAP tot0 : Z) (s : deflate_state),
  drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_lookahead s < MIN_LOOKAHEAD ->
  ds_lookahead (fill_window s) = 0 -> AI (fill_window s) = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s D HL E0.
  pose proof (DeflInvFast.drun_dwin ws hs PBL ILEN OCAP tot0 3 true s D) as W.
  destruct (DeflInvFw.fw_run 3 true ws hs ILEN s W HL) as (_ & _ & _ & _ & EX & _).
  assert (KML : MIN_LOOKAHEAD = 262) by reflexivity.
  destruct EX as [X|X]; [exact X | exfalso; rewrite E0 in X; lia].
Qed.
