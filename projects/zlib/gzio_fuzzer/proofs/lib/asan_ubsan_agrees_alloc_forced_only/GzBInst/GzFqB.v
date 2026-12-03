(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4 DAB_Q2 DAB_Q1a DAB_Q13.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** The flag at a deflate state, with [n] bytes of input for the call. *)
Definition fqx (x : deflate_state) (n f : Z) : Z :=
  if f =? Z_NO_FLUSH then 0
  else if f =? Z_FINISH then (if (ds_status x =? FINISH_STATE) && (ds_lookahead x =? 0) then 0 else 1)
  else if dquiet x && (n =? 0) then 0 else 1.

Lemma fqx_rng : forall x n f, 0 <= fqx x n f <= 1.
Proof.
  intros x n f. unfold fqx.
  destruct (f =? Z_NO_FLUSH); [lia|]. destruct (f =? Z_FINISH).
  - destruct ((ds_status x =? FINISH_STATE) && (ds_lookahead x =? 0)); lia.
  - destruct (dquiet x && (n =? 0)); lia.
Qed.

(** Q1: a forced call was not quiet ([n] is the call's input, the state's avail_in). *)
Theorem fq_q1 : forall inp d flush n,
  defl_pathgA4 inp flush (deflate_core d flush) d -> cs_avail_in (ds_strm d) = n ->
  defl_forced_core d flush = 1 -> fqx d n flush = 1.
Proof.
  intros inp d flush n P En F. unfold fqx.
  destruct (Z.eqb_spec flush Z_NO_FLUSH) as [E0|E0].
  { rewrite (defl_qa inp d flush P E0) in F. discriminate F. }
  destruct (Z.eqb_spec flush Z_FINISH) as [E1|E1].
  - destruct (Z.eqb_spec (ds_status d) FINISH_STATE) as [S|S]; [| reflexivity].
    destruct (Z.eqb_spec (ds_lookahead d) 0) as [L|L]; [| reflexivity].
    destruct (defl_qc inp d flush P E1 S L) as [F0 _]. rewrite F0 in F. discriminate F.
  - destruct (dquiet d) eqn:Q; [| reflexivity].
    destruct (Z.eqb_spec n 0) as [N|N]; [| reflexivity].
    destruct (defl_qb inp d flush P E1 Q ltac:(rewrite En; exact N)) as [F0 _]. rewrite F0 in F. discriminate F.
Qed.

(** Q3: a quiet call stays quiet ([n'] the input it leaves, at most its [n]). *)
Theorem fq_q3 : forall inp d flush n n',
  defl_pathgA4 inp flush (deflate_core d flush) d -> cs_avail_in (ds_strm d) = n -> 0 <= n' <= n ->
  fqx (fst (deflate_core d flush)) n' flush <= fqx d n flush.
Proof.
  intros inp d flush n n' P En Hn.
  pose proof (fqx_rng (fst (deflate_core d flush)) n' flush) as R'.
  destruct (Z.eq_dec (fqx d n flush) 1) as [E|E]; [lia|].
  pose proof (fqx_rng d n flush) as R. assert (Z0 : fqx d n flush = 0) by lia. rewrite Z0. clear E R.
  unfold fqx in Z0 |- *.
  destruct (Z.eqb_spec flush Z_NO_FLUSH) as [E0|E0]; [lia|].
  destruct (Z.eqb_spec flush Z_FINISH) as [E1|E1].
  - destruct (Z.eqb_spec (ds_status d) FINISH_STATE) as [S|S]; [| discriminate Z0].
    destruct (Z.eqb_spec (ds_lookahead d) 0) as [L|L]; [| discriminate Z0].
    destruct (defl_qc inp d flush P E1 S L) as (_ & S' & L'). rewrite S', L'. cbn. lia.
  - destruct (dquiet d) eqn:Q; [| discriminate Z0].
    destruct (Z.eqb_spec n 0) as [N|N]; [| discriminate Z0].
    destruct (defl_qb inp d flush P E1 Q ltac:(rewrite En; exact N)) as [_ Q']. rewrite Q'.
    replace (n' =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn. lia.
Qed.

