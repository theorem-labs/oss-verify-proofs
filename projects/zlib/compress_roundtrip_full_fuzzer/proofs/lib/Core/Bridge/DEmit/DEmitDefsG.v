(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DEmitDefsG — B1 (            ,           ): the emitter-side invariant at EVERY memory level
    the harness picks, beside [DEmitDefs]'s (memory level >= 5) one.

    - [em_core_w s]: [DEmitDefs.em_core] with its one pinned field [ec_lbs] (2048 <= lit_bufsize <= 32768)
      widened to 128 <= lit_bufsize <= 32768; every other field verbatim and in the same order.
    - [em_core_g m s]: memory level [m] in 1..9, lit_bufsize = 2 ^ (m + 6), and [em_core_w s].
    - [em_core_g_iff]: [em_core s <-> exists m, 5 <= m <= 9 /\ em_core_g m s]; [em_core_w_of] / [em_core_of_w]:
      the two directions at lit_bufsize >= 2048.  So every statement over [em_core] is a corollary of one over
      [em_core_g], and no consumer of [em_core] moves.  The proofs at memory levels 1-4 also need B2
      (S5's overlay bound below lit_bufsize 1456); this file only states the invariant.

    ADDITIVE: [DEmitDefs] is not edited; this file only Requires it.  Pure Gallina; no axiom. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Record em_core_w (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  ecw_level : 1 <= ubsan_halts.Z.DeflateState.ds_level s <= 9;
  ecw_strategy : 0 <= ubsan_halts.Z.DeflateState.ds_strategy s <= 4;
  ecw_dt : - 2 ^ 31 <= ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 31;
  ecw_lbs : 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768;
  ecw_lbs2 : exists k, ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 2 ^ k;
  ecw_pbl : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s * 4;
  ecw_symend : ubsan_halts.Z.DeflateState.ds_sym_end s = (ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1) * 3;
  ecw_pending : ubsan_halts.Z.DeflateState.ds_pending s = 0;
  ecw_pout : ubsan_halts.Z.DeflateState.ds_pending_out s = 0;
  ecw_biv : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7;
  ecw_bib : 0 <= ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16;
  ecw_pbb : forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) i < 256;
  ecw_tout : 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s);
  ecw_aout : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32;
  ecw_room : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
             + arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64;
  ecw_sn : ubsan_halts.Z.DeflateState.ds_sym_next s = 3 * ubsan_halts.Z.DeflateOverlay.nsym s;
  ecw_nsym : 0 <= ubsan_halts.Z.DeflateOverlay.nsym s <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1;
  ecw_syms : forall j, 0 <= j < ubsan_halts.Z.DeflateOverlay.nsym s -> ubsan_halts.Z.DeflateOverlay.sym_okb s j;
  ecw_hist : ubsan_halts.Z.DeflateOverlay.freq_hist s;
  ecw_optlen : ubsan_halts.Z.DeflateState.ds_opt_len s = 0;
  ecw_statlen : ubsan_halts.Z.DeflateState.ds_static_len s = 0;
  ecw_tl : ubsan_halts.Z.TreeModel.tree_lens s;
  ecw_fc : forall t i, 0 <= arr_get (ubsan_halts.Z.DeflateState.tree_fc s t) i < 65536;
  ecw_dl : forall t i, 0 <= arr_get (ubsan_halts.Z.DeflateState.tree_dl s t) i < 65536;
  ecw_depth : forall i, 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_depth s) i < 256;
  ecw_blc : forall i, 0 <= i < 16 -> 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_bl_count s) i < 65536 }.

Definition em_core_g (m : Z) (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  (1 <= m <= 9 /\ ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 2 ^ (m + 6)) /\ em_core_w s.

Lemma em_core_w_of : forall s, em_core s -> em_core_w s.
Proof. intros s H. destruct H. constructor; try assumption; lia. Qed.

Lemma em_core_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_w s -> em_core s.
Proof. intros s L H. destruct H. constructor; try assumption; lia. Qed.

(** a power of two in 2048..32768 is 2 ^ (m + 6) with m in 5..9 *)
Lemma pow2_lbs_m : forall k, 2048 <= 2 ^ k <= 32768 -> exists m, 5 <= m <= 9 /\ 2 ^ k = 2 ^ (m + 6).
Proof.
  intros k H.
  assert (Hk : 0 <= k) by (destruct (Z.ltb_spec k 0); [rewrite Z.pow_neg_r in H by lia; lia | lia]).
  assert (L : 11 <= k).
  { destruct (Z.ltb_spec k 11) as [Lt|]; [|lia].
    pose proof (Z.pow_le_mono_r 2 k 10 ltac:(lia) ltac:(lia)). change (2 ^ 10) with 1024 in *. lia. }
  assert (U : k <= 15).
  { destruct (Z.ltb_spec 15 k) as [Lt|]; [|lia].
    pose proof (Z.pow_le_mono_r 2 16 k ltac:(lia) ltac:(lia)). change (2 ^ 16) with 65536 in *. lia. }
  exists (k - 6). split; [lia|]. f_equal. lia.
Qed.

Lemma em_core_g_iff : forall s, em_core s <-> exists m, 5 <= m <= 9 /\ em_core_g m s.
Proof.
  intros s. split.
  - intros H. pose proof (ec_lbs _ H) as L. destruct (ec_lbs2 _ H) as [k Ek].
    rewrite Ek in L. destruct (pow2_lbs_m k L) as (m & Hm & E).
    exists m. split; [exact Hm|]. unfold em_core_g.
    split; [split; [lia|]; rewrite Ek; exact E|]. exact (em_core_w_of s H).
  - intros (m & Hm & G). unfold em_core_g in G. destruct G as ((_ & E) & H). apply em_core_of_w; [|exact H].
    rewrite E. pose proof (Z.pow_le_mono_r 2 11 (m + 6) ltac:(lia) ltac:(lia)). change (2 ^ 11) with 2048 in *. lia.
Qed.

(** the frame lemma at every memory level, as [DEmitDefs.em_core_frame] *)
Lemma em_core_w_frame : forall s s', em_view s' = em_view s -> em_core_w s -> em_core_w s'.
Proof.
  intros s s'; destruct s, s';
  repeat match goal with c : ubsan_halts.Z.DeflateState.cstrm |- _ => destruct c end;
  intros E; unfold em_view in E; cbn in E; injection E; intros; subst.
  match goal with H : em_core_w _ |- _ => destruct H end. constructor; assumption.
Qed.

Lemma em_core_g_frame : forall m s s', em_view s' = em_view s -> em_core_g m s -> em_core_g m s'.
Proof.
  intros m s s' E G. unfold em_core_g in *. destruct G as ((Hm & L) & H).
  split; [split; [exact Hm|]|exact (em_core_w_frame s s' E H)].
  unfold em_view in E. injection E. intros. congruence.
Qed.
