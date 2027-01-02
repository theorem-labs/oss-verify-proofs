(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * SwEntry — a trip's body starts with room for a whole lookahead (mmap-port,        D3 (a),           ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [ds_fill_entry]: after a slow / fast trip's fill, [strstart + MIN_LOOKAHEAD <= window_size]: either the
    lookahead already was MIN_LOOKAHEAD (WinInv's room), or fill_window ran its slide test, which leaves strstart
    below [w_size + max_dist = window_size - MIN_LOOKAHEAD] (            's M2Fill.fw_loop_ss).  One trip then
    moves strstart by at most MAX_MATCH, so a block flushed inside the body spans fewer than [window_size] bytes:
    at window 15 that is 65536, the stored block's 16-bit length (ZREmitBody.ZR_SpanGuard at memory level 9). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.CresChain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwEv
  Core.ZRTreeState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.J2M2.M2Fill.
Local Open Scope Z_scope.

(** A block flushed inside a trip's body, [k <= MAX_MATCH] bytes past the body's entry: if its start is still in the
    window, it spans fewer than [window_size] bytes. *)
Lemma flush_span_lt : forall g wrap done ev s3 sf k,
  EvOk g wrap done ev -> fe_s ev = s3 ->
  ls_strstart (d_ls (flush_block_only 0 s3)) = ls_strstart (d_ls sf) + k -> k <= MAX_MATCH ->
  ls_strstart (d_ls sf) + MIN_LOOKAHEAD <= 2 * dg_w_size g ->
  0 <= ls_blockstart (d_ls (fe_s ev)) -> fe_end ev - fe_start ev < 2 * dg_w_size g.
Proof.
  intros g wrap done ev s3 sf k HE Efes Ess Hk Hent Hb.
  destruct HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hsp & _).
  rewrite flush_block_only_ls in Ess. cbn [ls_strstart setL_blockstart] in Ess.
  rewrite Efes in Hb, Hsp. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. lia.
Qed.

Lemma fill_true_entry : forall s, GeomOk (d_cfg s) ->
  ls_strstart (d_ls s) <= 2 * dg_w_size (d_cfg s) ->
  ls_strstart (d_ls (fill_if true s)) + MIN_LOOKAHEAD <= 2 * dg_w_size (d_cfg s).
Proof.
  intros s Hg Hss.
  pose proof (go_maxd _ Hg) as Hmd.
  unfold fill_if, fill_window. cbv zeta. cbn [d_ls setD_ls setD_strm fst].
  destruct (M2Fill.fw_highwater_ls
              (fst (fw_loop (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s))))
    as (Ess & _).
  rewrite Ess.
  pose proof (M2Fill.fw_loop_ss (Z.to_nat (zlen (zs_in (d_strm s))) + 2) (d_cfg s) (d_wrap s) (d_ls s) (d_strm s)
                Hg Hss ltac:(lia)) as H.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. lia.
Qed.

Lemma ds_fill_entry : forall g slid s, GeomOk g -> d_cfg s = g -> WinInv g slid (d_ls s) (d_strm s) ->
  ls_strstart (d_ls (ds_fill s)) + MIN_LOOKAHEAD <= 2 * dg_w_size g.
Proof.
  intros g slid s Hg Ec HW.
  pose proof (wi_room _ _ _ _ HW) as Hr. pose proof (wi_wsize _ _ _ _ HW) as Hws.
  pose proof (wi_la _ _ _ _ HW) as Hla.
  unfold ds_fill, ds_need.
  destruct (Z.ltb_spec (ls_lookahead (d_ls s)) MIN_LOOKAHEAD) as [Hlt|Hge].
  - subst g. apply fill_true_entry; [exact Hg | lia].
  - cbn [fill_if]. lia.
Qed.
