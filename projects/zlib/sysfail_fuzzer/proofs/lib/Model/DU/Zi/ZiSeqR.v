(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.
Open Scope Z_scope.

 
Definition rqp (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).

 
Definition SEQr (s s' : inflate_state) : Prop := InflateIeq.SEQ s s' /\ rqp s' = rqp s.

Lemma seqr_seq : forall s s', SEQr s s' -> InflateIeq.SEQ s s'.
Proof. intros s s' (H & _). exact H. Qed.

Lemma seqr_rqp : forall s s', SEQr s s' -> rqp s' = rqp s.
Proof. intros s s' (_ & H). exact H. Qed.

Lemma rqp_inv : forall s s', rqp s' = rqp s -> is_reqwrap s' = is_reqwrap s /\ is_reqbits s' = is_reqbits s.
Proof. intros s s' H. unfold rqp in H. injection H. intros H1 H2. split; assumption. Qed.

Lemma rqp_mk : forall s s', is_reqwrap s' = is_reqwrap s -> is_reqbits s' = is_reqbits s -> rqp s' = rqp s.
Proof. intros s s' H1 H2. unfold rqp. rewrite H1, H2. reflexivity. Qed.

Lemma seqr_reqwrap : forall s s', SEQr s s' -> is_reqwrap s' = is_reqwrap s.
Proof. intros s s' H. exact (proj1 (rqp_inv _ _ (seqr_rqp _ _ H))). Qed.

Lemma seqr_reqbits : forall s s', SEQr s s' -> is_reqbits s' = is_reqbits s.
Proof. intros s s' H. exact (proj2 (rqp_inv _ _ (seqr_rqp _ _ H))). Qed.

Lemma seqr_mk : forall s s', InflateIeq.SEQ s s' -> is_reqwrap s' = is_reqwrap s -> is_reqbits s' = is_reqbits s -> SEQr s s'.
Proof. intros s s' H H1 H2. split; [exact H| exact (rqp_mk _ _ H1 H2)]. Qed.

 
Lemma rqp_keep : forall s s' t t', rqp s' = rqp s -> rqp t = rqp s -> rqp t' = rqp s' -> rqp t' = rqp t.
Proof. intros s s' t t' H Ht Ht'. rewrite Ht', Ht. exact H. Qed.
