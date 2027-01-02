(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                          with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.DEmitDefs — the definitions group D's pair statements use.

    Split out of [DEmitIface] (which re-exports this file) so that group D's
    proof files can import the definitions and [DEmitIface] can in turn
    import the proofs: no file of the interface is changed in meaning, and a
    consumer that does [Require Import DEmitIface] sees exactly the same
    names.  See [DEmitIface] for what each definition is for.

    Ownership: group D (pc-deflate).  Reviewer: the part C lead. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.TreeModel ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* [bs_of] (S5 block state -> RT's) comes from [IRelDefl], shared with group M. *)

(* ------------------------------------------------------------------------- *)
(* 1.  The side conditions                                                   *)
(* ------------------------------------------------------------------------- *)

(** The emission-side invariant.  Field for field, the fields of
    [Z.RefDeflSafeFB.fb_entry] that do not mention the window, [strstart],
    [lookahead] or [block_start], plus [ec_pout]/[ec_pending] (the queue is
    empty: zlib drains it before the deflate loop runs and after every flush
    that leaves [avail_out > 0]) and [ec_room] (RT's [total_out] is a plain
    [Z], S5's wraps at 2^64; [total_out + avail_out] is constant across a
    flush). *)
Record em_core (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  ec_level : 1 <= ubsan_halts.Z.DeflateState.ds_level s <= 9;
  ec_strategy : 0 <= ubsan_halts.Z.DeflateState.ds_strategy s <= 4;
  ec_dt : - 2 ^ 31 <= ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 31;
  ec_lbs : 128 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s <= 32768;
  ec_lbs2 : exists k, ubsan_halts.Z.DeflateState.ds_lit_bufsize s = 2 ^ k;
  ec_pbl : arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) = ubsan_halts.Z.DeflateState.ds_lit_bufsize s * 4;
  ec_symend : ubsan_halts.Z.DeflateState.ds_sym_end s = (ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1) * 3;
  ec_pending : ubsan_halts.Z.DeflateState.ds_pending s = 0;
  ec_pout : ubsan_halts.Z.DeflateState.ds_pending_out s = 0;
  ec_biv : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7;
  ec_bib : 0 <= ubsan_halts.Z.DeflateState.ds_bi_buf s < 2 ^ 16;
  ec_pbb : forall i, 0 <= i < arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) -> 0 <= arr_get
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) i < 256;
  ec_tout : 0 <= ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s);
  ec_aout : 0 <= ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) < 2 ^ 32;
  ec_room : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
    ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s)
            + arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) < 2 ^ 64;
  ec_sn : ubsan_halts.Z.DeflateState.ds_sym_next s = 3 * ubsan_halts.Z.DeflateOverlay.nsym s;
  ec_nsym : 0 <= ubsan_halts.Z.DeflateOverlay.nsym s <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1;
  ec_syms : forall j, 0 <= j < ubsan_halts.Z.DeflateOverlay.nsym s -> ubsan_halts.Z.DeflateOverlay.sym_okb s j;
  ec_hist : ubsan_halts.Z.DeflateOverlay.freq_hist s;
  ec_optlen : ubsan_halts.Z.DeflateState.ds_opt_len s = 0;
  ec_statlen : ubsan_halts.Z.DeflateState.ds_static_len s = 0;
  ec_tl : ubsan_halts.Z.TreeModel.tree_lens s;
  ec_fc : forall t i, 0 <= arr_get (ubsan_halts.Z.DeflateState.tree_fc s t) i < 65536;
  ec_dl : forall t i, 0 <= arr_get (ubsan_halts.Z.DeflateState.tree_dl s t) i < 65536;
  ec_depth : forall i, 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_depth s) i < 256;
  ec_blc : forall i, 0 <= i < 16 -> 0 <= arr_get (ubsan_halts.Z.DeflateState.ds_bl_count s) i < 65536 }.

(** Between two trips of the deflate loops: room for one more symbol
    ([sym_next < sym_end]). *)
Definition em_inv (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop :=
  em_core s /\ ubsan_halts.Z.DeflateOverlay.nsym s < ubsan_halts.Z.DeflateState.ds_lit_bufsize s - 1.

(** The window/[strstart] facts a flush needs (the rest of [fb_entry]),
    on RT's side, over [d_cfg] and [d_ls] only. *)
Definition fb_lz (t : RtDeflate14.DSt) : Prop :=
  256 <= Chunk.dg_w_size (RtDeflate14.d_cfg t) <= 32768
  /\ RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) = 2 * Chunk.dg_w_size (RtDeflate14.d_cfg t)
  /\ 0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
  /\ 0 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) < 2 ^ 32
  /\ - 2 ^ 63 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
  /\ (forall i, 0 <= i < RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) -> 0 <= RtDeflate14.ls_window (RtDeflate14.d_ls
    t) i < 256).

(** The fields [em_core] reads. *)
Definition em_view (s : ubsan_halts.Z.DeflateState.deflate_state) :=
  (ubsan_halts.Z.DeflateState.ds_level s, ubsan_halts.Z.DeflateState.ds_strategy s,
    ubsan_halts.Z.DeflateState.ds_lit_bufsize s, ubsan_halts.Z.DeflateState.ds_sym_end s,
   ubsan_halts.Z.DeflateState.ds_pending_buf s, ubsan_halts.Z.DeflateState.ds_pending s,
     ubsan_halts.Z.DeflateState.ds_pending_out s, ubsan_halts.Z.DeflateState.ds_bi_buf s,
     ubsan_halts.Z.DeflateState.ds_bi_valid s,
   ubsan_halts.Z.DeflateState.ds_sym_next s, ubsan_halts.Z.DeflateState.ds_opt_len s,
     ubsan_halts.Z.DeflateState.ds_static_len s,
   (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s,
     ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s,
    ubsan_halts.Z.DeflateState.ds_bl_tree_fc s, ubsan_halts.Z.DeflateState.ds_bl_tree_dl s,
      ubsan_halts.Z.DeflateState.ds_bl_count s, ubsan_halts.Z.DeflateState.ds_heap s,
      ubsan_halts.Z.DeflateState.ds_depth s),
   (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s),
     ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s),
     ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s))).

(** Destruct both states down to their fields and identify the viewed ones;
    every [em_core] field statement then converts (only projections differ). *)
Local Ltac em_view_subst :=
  intros s s'; destruct s, s';
  repeat match goal with c : ubsan_halts.Z.DeflateState.cstrm |- _ => destruct c end;
  intros E; unfold em_view in E; cbn in E; injection E; intros; subst.

Lemma em_core_frame : forall s s', em_view s' = em_view s -> em_core s -> em_core s'.
Proof.
  em_view_subst. match goal with H : em_core _ |- _ => destruct H end. constructor; assumption.
Qed.

Lemma em_inv_frame : forall s s', em_view s' = em_view s -> em_inv s -> em_inv s'.
Proof.
  intros s s' E [H Hn]. split; [exact (em_core_frame s s' E H)|].
  clear H. revert s s' E Hn. em_view_subst. assumption.
Qed.

Lemma em_inv_core : forall s, em_inv s -> em_core s.
Proof. intros s [H _]. exact H. Qed.
