(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4dCall —        D4d: what one deflate() call does to the rank, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    The rank is lexicographic: the work left [rkC], then the phase [rkP] (header owed, data, trailer owed), then the
    bits pending.  One call never raises the first two, and when it keeps both it wrote at most a marker's bits
    (10 for partial, 42 for sync / full, none otherwise).  [call_rank] says so for any state with the plain
    invariant [rkI], the writer's bit count in 0..16, and (for the stored path) the window's geometry; its codes
    are Z_OK or Z_BUF_ERROR, and Z_STREAM_END only under Z_FINISH. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.J2M1.M1Status Core.J2M1.M1Status2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M1.M1RleCalls Core.J2M1.M1HuffCalls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M3.M3Room.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank Core.ZL2.D4dTrip
  Core.ZL2.D4dStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.LetStep.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Status and wrap through deflate_stored *)

Lemma fp_wrap : forall s, d_wrap (flush_pending s) = d_wrap s.
Proof. intros s. destruct (flush_pending_frame s) as (_ & _ & W & _). exact W. Qed.

Ltac sw_close :=
  repeat (cbn [d_status d_wrap setD_ls setD_ts setD_strm setD_lastflush fst snd]; rewrite ?fp_status, ?fp_wrap);
  try reflexivity.

Definition SW (a b : DSt) : Prop := d_status b = d_status a /\ d_wrap b = d_wrap a.

Lemma dst_step_sw : forall f mb s, SW s (snd (dst_step f mb s)).
Proof.
  intros f mb s. unfold dst_step, SW. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn [snd]; split; sw_close.
Qed.

Lemma dst_loop_sw : forall n f mb s, SW s (snd (dst_loop n f mb s)).
Proof.
  induction n as [|n IH]; intros f mb s; cbn [dst_loop]; [split; reflexivity|].
  pose proof (dst_step_sw f mb s) as (S1 & W1).
  destruct (dst_step f mb s) as [[brk l] s1]. cbn [snd] in S1, W1.
  destruct brk; [cbn [snd]; split; assumption|].
  destruct (Z.eqb l 0); [|cbn [snd]; split; assumption].
  destruct (IH f mb s1) as (S2 & W2). split; congruence.
Qed.

Lemma dst_win_sw : forall g used s, SW s (dst_highwater (dst_win_update g used s)).
Proof.
  intros g used s. unfold dst_highwater, dst_win_update, SW. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; split; sw_close.
Qed.

Local Definition SW_snd (s : DSt) (r : BlockState * DSt) : Prop := SW s (snd r).
Lemma dst_tail_sw : forall f g s, SW s (snd (dst_tail f g s)).
Proof.
  intros f g s. change (SW_snd s (dst_tail f g s)).
  assert (F0 : forall x, SW s x -> SW s (flush_pending x)).
  { intros x [A B]. split; [rewrite fp_status; exact A | rewrite fp_wrap; exact B]. }
  assert (S0 : SW s s) by (split; reflexivity).
  cbv beta delta [dst_tail].
  LetStep.keep_lets ltac:(fun v => lazymatch type of v with DSt => constr:(SW s) | _ => constr:(True) end)
    ltac:(idtac; match goal with K : SW s _ |- _ => first [exact K | exact (F0 _ K)] end).
Qed.

Lemma deflate_stored_sw : forall f s bs s', deflate_stored f s = (bs, s') -> SW s s'.
Proof.
  intros f s bs s' E. unfold deflate_stored in E. cbv zeta in E.
  pose proof (dst_loop_sw (Z.to_nat (zs_availout (d_strm s) / 5) + 3) f
                (zmin (dg_pending_buf_size (d_cfg s) - 5) (dg_w_size (d_cfg s))) s) as (S1 & W1).
  destruct (dst_loop _ f _ s) as [last0 s1]. cbn [fst snd] in E, S1, W1.
  pose proof (dst_win_sw (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1) as (S3 & W3).
  destruct (negb (last0 =? 0)).
  - injection E as _ <-. split; congruence.
  - pose proof (dst_tail_sw f (d_cfg s)
                  (dst_highwater (dst_win_update (d_cfg s) (zlen (zs_in (d_strm s)) - zlen (zs_in (d_strm s1))) s1)))
      as (S4 & W4).
    rewrite E in S4, W4. cbn [snd] in S4, W4. split; congruence.
Qed.

(** ** 2. dispatch *)

(** What the stored path needs of a state: the geometry, the writer, the window *)
Definition GW (s : DSt) : Prop :=
  SV s /\ 1 <= dg_w_size (d_cfg s) /\ dg_w_size (d_cfg s) <= ls_windowsize (d_ls s)
  /\ 8 <= dg_pending_buf_size (d_cfg s) /\ ls_strstart (d_ls s) <= ls_windowsize (d_ls s).

Lemma dispatch_spec : forall f s bs s', rkI s -> GW s -> dispatch f s = (bs, s') -> FnSpec f s bs s' /\ SW s s'.
Proof.
  intros f s bs s' Is (Vs & G1 & G2 & G3 & G4) E. unfold dispatch in E. cbv zeta in E.
  assert (Hst : deflate_stored f s = (bs, s') -> FnSpec f s bs s' /\ SW s s')
    by (intros E'; split; [exact (deflate_stored_fn f s bs s' Is Vs G1 G2 G3 G4 E') | exact (deflate_stored_sw _ _ _ _ E')]).
  destruct (Z.eqb (dg_level (d_cfg s)) 0); [exact (Hst E)|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY).
  { split; [exact (deflate_huff_fn _ _ _ _ E)|].
    split; [exact (M1HuffCalls.deflate_huff_status _ _ _ _ E) | exact (proj1 (M3Room.deflate_huff_rc _ _ _ _ E))]. }
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE).
  { split; [exact (deflate_rle_fn _ _ _ _ E)|].
    split; [exact (M1RleCalls.deflate_rle_status _ _ _ _ E) | exact (proj1 (M3Room.deflate_rle_rc _ _ _ _ E))]. }
  destruct (cfg_func (dg_level (d_cfg s))).
  - exact (Hst E).
  - split; [exact (deflate_fast_fn _ _ _ _ E)|].
    split; [exact (deflate_fast_status _ _ _ _ E) | exact (proj1 (M3Room.deflate_fast_rc _ _ _ _ E))].
  - split; [exact (deflate_slow_fn _ _ _ _ E)|].
    split; [exact (deflate_slow_status _ _ _ _ E) | exact (proj1 (M3Room.deflate_slow_rc _ _ _ _ E))].
Qed.
