(*                   (the     's       , TEAM BOARD                  , option (b)). zlib 1.4's inflate_state has two
   fields the 1.3.1 one did not: reqwrap (S + 20) and reqbits (S + 64), the wrap / windowBits REQUESTED at
   inflateInit2 / inflateReset2. The 1.4 inflateReset and inflateSync READ them (wbits := reqbits, wrap := reqwrap).
   InflateIeq.SEQ (the model state against its twin in memory) does not see them: icoreq has 21 fields and neither
   is one, so a representation that only says `SEQ s s'` lets the twin hold any requested pair, and the hooked reset
   cannot be stated against the model's row. The ruling: icoreq and SEQ do not change; the representation carries
   the pair's equality BESIDE SEQ, packed under one name so that srep_inf keeps its number of conjuncts.
   This text is that name. Model imports only (no layer, no address table, no tactic flag): DU, DP and DUA all
   Require it. [rqp] is convertible to DU/ZtKeepQ's [rq] (the same pair), so that text's "the pair is kept" lemmas
   (ihm_rq, rq_loop_h, uw_rq, ileave_rq, ..) close an [rqp] goal by [exact]. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
Open Scope Z_scope.

(** the requested pair *)
Definition rqp (s : inflate_state) : Z * Z := (is_reqwrap s, is_reqbits s).

(** the model state [s] against its twin [s']: SEQ, and the same requested pair *)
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

(** a step that keeps the pair on both sides *)
Lemma rqp_keep : forall s s' t t', rqp s' = rqp s -> rqp t = rqp s -> rqp t' = rqp s' -> rqp t' = rqp t.
Proof. intros s s' t t' H Ht Ht'. rewrite Ht', Ht. exact H. Qed.
