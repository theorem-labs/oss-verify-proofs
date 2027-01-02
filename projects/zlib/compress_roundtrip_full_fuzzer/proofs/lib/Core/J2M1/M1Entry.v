(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         (J2-M1,           ): deflate()'s prefix and deflate_body, at Z_NO_FLUSH / Z_FINISH with room. Before
   FINISH_STATE: the entry drain (if bytes are queued) or the Z_BUF_ERROR corner, then deflate_body; in BUSY_STATE that
   is deflate_run. In FINISH_STATE: Z_NO_FLUSH is Z_STREAM_ERROR; Z_FINISH drains, then deflate_body answers
   Z_BUF_ERROR if input is left, else (no lookahead) the trailer or, once written, Z_STREAM_END. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwEv Core.SwStep.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma zlen_nil : forall (l : list Z), Z.eqb (zlen l) 0 = true -> l = [].
Proof.
  intros l H. apply Z.eqb_eq in H. destruct l as [|x l]; [reflexivity|].
  exfalso. unfold zlen in H. cbn [length] in H. lia.
Qed.

Lemma zlen_not_nil : forall (l : list Z), Z.eqb (zlen l) 0 = false -> l <> [].
Proof. intros l H E. subst l. discriminate H. Qed.

Lemma deflate_entry_nf : forall flush t c t1,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> d_status t <> FINISH_STATE -> 0 < zs_availout (d_strm t) ->
  deflate flush t = DfRet c t1 ->
  (bw_out (ts_bw (d_ts t)) <> []
   /\ ((zs_availout (d_strm (flush_pending (setD_lastflush flush t))) = 0 /\ c = Z_OK
        /\ t1 = setD_lastflush (-1) (flush_pending (setD_lastflush flush t)))
       \/ (zs_availout (d_strm (flush_pending (setD_lastflush flush t))) <> 0
           /\ deflate_body flush (flush_pending (setD_lastflush flush t)) = DfRet c t1)))
  \/ (bw_out (ts_bw (d_ts t)) = []
      /\ ((zs_in (d_strm t) = [] /\ c = Z_BUF_ERROR /\ t1 = setD_lastflush flush t)
          \/ deflate_body flush (setD_lastflush flush t) = DfRet c t1)).
Proof.
  intros flush t c t1 Hfl Hst Havo H. unfold deflate in H. cbv zeta in H.
  replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in H by (destruct Hfl as [-> | ->]; reflexivity).
  replace (Z.eqb (d_status t) FINISH_STATE && negb (Z.eqb flush Z_FINISH)) with false in H
    by (destruct (Z.eqb_spec (d_status t) FINISH_STATE); [contradiction | reflexivity]).
  replace (Z.eqb (zs_availout (d_strm t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in H.
  change (d_ts (setD_lastflush flush t)) with (d_ts t) in H.
  change (d_strm (setD_lastflush flush t)) with (d_strm t) in H.
  revert H. destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts t)))) 0) eqn:Ez; cbn [negb]; intros H; cbv iota in H.
  - right. split; [exact (zlen_nil _ Ez)|].
    revert H.
    destruct (Z.eqb (zlen (zs_in (d_strm t))) 0 && Z.leb (RANK flush) (RANK (d_lastflush t))
              && negb (Z.eqb flush Z_FINISH)) eqn:Eb; intros H.
    + left. apply andb_prop in Eb. destruct Eb as [Eb _]. apply andb_prop in Eb. destruct Eb as [Eb _].
      injection H as <- <-. split; [exact (zlen_nil _ Eb) | split; reflexivity].
    + right. exact H.
  - left. split; [exact (zlen_not_nil _ Ez)|].
    revert H. destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0) eqn:Ea; intros H.
    + left. apply Z.eqb_eq in Ea. injection H as <- <-. split; [exact Ea | split; reflexivity].
    + right. apply Z.eqb_neq in Ea. split; [exact Ea | exact H].
Qed.

Lemma deflate_entry_fin : forall flush t c t1,
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> d_status t = FINISH_STATE -> 0 < zs_availout (d_strm t) ->
  deflate flush t = DfRet c t1 ->
  (flush = Z_NO_FLUSH /\ c = Z_STREAM_ERROR /\ t1 = t)
  \/ (flush = Z_FINISH
      /\ ((bw_out (ts_bw (d_ts t)) <> [] /\ zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t))) = 0
           /\ c = Z_OK /\ t1 = setD_lastflush (-1) (flush_pending (setD_lastflush Z_FINISH t)))
          \/ (bw_out (ts_bw (d_ts t)) <> [] /\ zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t))) <> 0
              /\ deflate_body Z_FINISH (flush_pending (setD_lastflush Z_FINISH t)) = DfRet c t1)
          \/ (bw_out (ts_bw (d_ts t)) = [] /\ deflate_body Z_FINISH (setD_lastflush Z_FINISH t) = DfRet c t1))).
Proof.
  intros flush t c t1 Hfl Hst Havo H. unfold deflate in H. cbv zeta in H.
  replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in H by (destruct Hfl as [-> | ->]; reflexivity).
  rewrite Hst in H. change (Z.eqb FINISH_STATE FINISH_STATE) with true in H. cbn [andb] in H.
  destruct Hfl as [-> | ->].
  - left. change (negb (Z.eqb Z_NO_FLUSH Z_FINISH)) with true in H. cbv iota in H.
    injection H as <- <-. split; [reflexivity | split; reflexivity].
  - right. split; [reflexivity|].
    change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in H. cbv iota in H.
    replace (Z.eqb (zs_availout (d_strm t)) 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
    cbv iota in H.
    change (d_ts (setD_lastflush Z_FINISH t)) with (d_ts t) in H.
    change (d_strm (setD_lastflush Z_FINISH t)) with (d_strm t) in H.
    revert H. destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts t)))) 0) eqn:Ez; cbn [negb]; intros H; cbv iota in H.
    + right; right. split; [exact (zlen_nil _ Ez)|].
      revert H. change (negb (Z.eqb Z_FINISH Z_FINISH)) with false. rewrite andb_false_r. intros H.
      cbv iota in H. exact H.
    + revert H.
      destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t)))) 0) eqn:Ea; intros H.
      * left. apply Z.eqb_eq in Ea. injection H as <- <-.
        split; [exact (zlen_not_nil _ Ez) | split; [exact Ea | split; reflexivity]].
      * right; left. apply Z.eqb_neq in Ea. split; [exact (zlen_not_nil _ Ez) | split; [exact Ea | exact H]].
Qed.

Lemma body_busy : forall flush s, d_status s = BUSY_STATE -> deflate_body flush s = deflate_run flush s.
Proof.
  intros flush s H. unfold deflate_body. cbv zeta. rewrite H.
  change (Z.eqb BUSY_STATE FINISH_STATE) with false. change (Z.eqb BUSY_STATE INIT_STATE) with false.
  cbn [andb]. cbv iota. rewrite H.
  change (Z.eqb BUSY_STATE INIT_STATE) with false. change (Z.eqb BUSY_STATE GZIP_STATE) with false.
  cbv iota. reflexivity.
Qed.

Lemma body_fin_in : forall f s, d_status s = FINISH_STATE -> zs_in (d_strm s) <> [] ->
  deflate_body f s = DfRet Z_BUF_ERROR s.
Proof.
  intros f s H Hin. unfold deflate_body. rewrite H. change (Z.eqb FINISH_STATE FINISH_STATE) with true.
  replace (Z.eqb (zlen (zs_in (d_strm s))) 0) with false
    by (symmetry; destruct (Z.eqb (zlen (zs_in (d_strm s))) 0) eqn:E; [exfalso; exact (Hin (zlen_nil _ E)) | reflexivity]).
  reflexivity.
Qed.

Lemma body_fin : forall s, d_status s = FINISH_STATE -> zs_in (d_strm s) = [] -> ls_lookahead (d_ls s) = 0 ->
  deflate_body Z_FINISH s = (if Z.leb (d_wrap s) 0 then DfRet Z_STREAM_END s else deflate_trailer s).
Proof.
  intros s H Hin Hla. unfold deflate_body. cbv zeta. rewrite H, Hin.
  change (zlen (@nil Z)) with 0. change (Z.eqb FINISH_STATE FINISH_STATE) with true.
  change (Z.eqb 0 0) with true. change (Z.eqb FINISH_STATE INIT_STATE) with false.
  cbn [andb negb]. cbv iota. rewrite H.
  change (Z.eqb FINISH_STATE INIT_STATE) with false. change (Z.eqb FINISH_STATE GZIP_STATE) with false.
  cbv iota. unfold deflate_run. cbv zeta. rewrite Hin, Hla, H.
  change (zlen (@nil Z)) with 0. change (Z.eqb 0 0) with true.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. change (Z.eqb FINISH_STATE FINISH_STATE) with true.
  change (Z.eqb Z_FINISH Z_FINISH) with true. cbn [negb andb orb]. cbv iota. reflexivity.
Qed.
