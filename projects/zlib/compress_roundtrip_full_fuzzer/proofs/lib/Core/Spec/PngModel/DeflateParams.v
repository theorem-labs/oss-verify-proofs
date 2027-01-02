(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.DeflateParams — transcription of zlib-1.3.1's [deflateParams] ([deflate.c:752-794]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT, in [Spec.PngModel.Deflate]'s tier and conventions (J2-M3,
    g-residue,           , DRAFT r0 for               's review).  Kept out of [Deflate.v] so that its text, and every
    bridge file that names it, stays byte for byte.

    Source ([materials/zlib-1.3.1/deflate.c]):
    {v
    int ZEXPORT deflateParams(z_streamp strm, int level, int strategy) {
        ...
        if (deflateStateCheck(strm)) return Z_STREAM_ERROR;
        s = strm->state;
        if (level == Z_DEFAULT_COMPRESSION) level = 6;          (FASTEST is OFF)
        if (level < 0 || level > 9 || strategy < 0 || strategy > Z_FIXED) {
            return Z_STREAM_ERROR;
        }
        func = configuration_table[s->level].func;
        if ((strategy != s->strategy || func != configuration_table[level].func) &&
            s->last_flush != -2) {
            int err = deflate(strm, Z_BLOCK);
            if (err == Z_STREAM_ERROR)
                return err;
            if (strm->avail_in || (s->strstart - s->block_start) + s->lookahead)
                return Z_BUF_ERROR;
        }
        if (s->level != level) {
            if (s->level == 0 && s->matches != 0) {
                if (s->matches == 1)
                    slide_hash(s);
                else
                    CLEAR_HASH(s);
                s->matches = 0;
            }
            s->level = level;
            s->max_lazy_match   = configuration_table[level].max_lazy;
            s->good_match       = configuration_table[level].good_length;
            s->nice_match       = configuration_table[level].nice_length;
            s->max_chain_length = configuration_table[level].max_chain;
        }
        s->strategy = strategy;
        return Z_OK;
    }
    v}

    Notes on the transcription.
    - [deflateStateCheck] is the caller's: the model's [DSt] is a live state (as for [deflate]).
    - [func] is compared through [cfg_func], the model's [configuration_table[.].func] ([Chunk.v]).
    - [strm->avail_in] is [zlen (zs_in (d_strm s))], as in [deflate].
    - The level change touches only [d_cfg]'s level and its four configuration numbers; the strategy change only its
      strategy.  Window, hash and buffer geometry are untouched (the C writes no other field).
    - [s->matches] is [ts_matches] (in stored mode, [deflate_stored]'s window-slide count: [dst_win_update]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Checksum Core.Spec.PngModel.Chunk Core.Spec.PngModel.Trees
  Core.Spec.PngModel.Deflate.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** [configuration_table[a].func != configuration_table[b].func]. *)
Definition dfn_eqb (a b : DeflateFn) : bool :=
  match a, b with
  | DfStored, DfStored | DfFast, DfFast | DfSlow, DfSlow => true
  | _, _ => false
  end.

(** [:786-790]: the level and its four configuration numbers. *)
Definition dg_set_level (level : Z) (g : DeflGeom) : DeflGeom :=
  mkDeflGeom level (dg_strategy g) (dg_wrap g) (dg_w_bits g) (dg_w_size g) (dg_w_mask g) (dg_window_size g)
    (dg_hash_bits g) (dg_hash_size g) (dg_hash_mask g) (dg_hash_shift g) (dg_lit_bufsize g)
    (dg_pending_buf_bytes g) (dg_pending_buf_size g) (dg_sym_buf_off g) (dg_sym_end g) (dg_max_dist g)
    (cfg_good_length level) (cfg_max_lazy level) (cfg_nice_length level) (cfg_max_chain level).

(** [:792]: the strategy. *)
Definition dg_set_strategy (strategy : Z) (g : DeflGeom) : DeflGeom :=
  mkDeflGeom (dg_level g) strategy (dg_wrap g) (dg_w_bits g) (dg_w_size g) (dg_w_mask g) (dg_window_size g)
    (dg_hash_bits g) (dg_hash_size g) (dg_hash_mask g) (dg_hash_shift g) (dg_lit_bufsize g)
    (dg_pending_buf_bytes g) (dg_pending_buf_size g) (dg_sym_buf_off g) (dg_sym_end g) (dg_max_dist g)
    (dg_good_match g) (dg_max_lazy_match g) (dg_nice_match g) (dg_max_chain_length g).

(** [:778-792]: everything after the flush. *)
Definition params_set (level strategy : Z) (s : DSt) : DSt :=
  let g := d_cfg s in
  let s1 :=
    if negb (Z.eqb (dg_level g) level) then
      let s0 :=
        if (Z.eqb (dg_level g) 0) && negb (Z.eqb (ts_matches (d_ts s)) 0) then
          let l := if Z.eqb (ts_matches (d_ts s)) 1 then slide_hash g (d_ls s) else clear_hash g (d_ls s) in
          setD_ts (set_matches 0 (d_ts s)) (setD_ls l s)
        else s in
      setD_cfg (dg_set_level level (d_cfg s0)) s0
    else s in
  setD_cfg (dg_set_strategy strategy (d_cfg s1)) s1.

(** [:752-794]. *)
Definition deflate_params (level0 strategy : Z) (s : DSt) : DfOut :=
  let level := if Z.eqb level0 (-1) then 6 else level0 in          (* Z_DEFAULT_COMPRESSION *)
  if (Z.ltb level 0) || (Z.ltb 9 level) || (Z.ltb strategy 0) || (Z.ltb Z_FIXED strategy)
  then DfRet Z_STREAM_ERROR s
  else
    let g := d_cfg s in
    if (negb (Z.eqb strategy (dg_strategy g)) || negb (dfn_eqb (cfg_func (dg_level g)) (cfg_func level)))
       && negb (Z.eqb (d_lastflush s) (-2))
    then
      match deflate Z_BLOCK s with
      | DfUnmodelled => DfUnmodelled
      | DfRet err s1 =>
          if Z.eqb err Z_STREAM_ERROR then DfRet err s1
          else if negb (Z.eqb (zlen (zs_in (d_strm s1))) 0)
                  || negb (Z.eqb ((ls_strstart (d_ls s1) - ls_blockstart (d_ls s1)) + ls_lookahead (d_ls s1)) 0)
          then DfRet Z_BUF_ERROR s1
          else DfRet Z_OK (params_set level strategy s1)
      end
    else DfRet Z_OK (params_set level strategy s).

(** ** Facts the statement relies on (not part of the trusted text) *)

(** The geometry deflateParams keeps: every [DeflGeom] field but the level, the strategy and the four configuration
    numbers. *)
Definition dg_frame (g g' : DeflGeom) : Prop :=
  dg_wrap g' = dg_wrap g /\ dg_w_bits g' = dg_w_bits g /\ dg_w_size g' = dg_w_size g
  /\ dg_w_mask g' = dg_w_mask g /\ dg_window_size g' = dg_window_size g /\ dg_hash_bits g' = dg_hash_bits g
  /\ dg_hash_size g' = dg_hash_size g /\ dg_hash_mask g' = dg_hash_mask g /\ dg_hash_shift g' = dg_hash_shift g
  /\ dg_lit_bufsize g' = dg_lit_bufsize g /\ dg_pending_buf_bytes g' = dg_pending_buf_bytes g
  /\ dg_pending_buf_size g' = dg_pending_buf_size g /\ dg_sym_buf_off g' = dg_sym_buf_off g
  /\ dg_sym_end g' = dg_sym_end g /\ dg_max_dist g' = dg_max_dist g.

Lemma params_set_frame : forall level strategy s, dg_frame (d_cfg s) (d_cfg (params_set level strategy s)).
Proof.
  intros level strategy s. unfold params_set.
  destruct (negb (Z.eqb (dg_level (d_cfg s)) level));
    [destruct ((Z.eqb (dg_level (d_cfg s)) 0) && negb (Z.eqb (ts_matches (d_ts s)) 0))|];
    cbn; repeat split.
Qed.

(** What [params_set] leaves alone: the stream (input, output, totals, check value), the bit writer and the
    pending queue, the status, the wrapper, [last_flush], and the window and its positions. *)
Lemma params_set_keeps : forall level strategy s,
  let s' := params_set level strategy s in
  d_strm s' = d_strm s /\ ts_bw (d_ts s') = ts_bw (d_ts s) /\ d_status s' = d_status s /\ d_wrap s' = d_wrap s
  /\ d_lastflush s' = d_lastflush s /\ ls_window (d_ls s') = ls_window (d_ls s)
  /\ ls_strstart (d_ls s') = ls_strstart (d_ls s) /\ ls_blockstart (d_ls s') = ls_blockstart (d_ls s)
  /\ ls_lookahead (d_ls s') = ls_lookahead (d_ls s) /\ ls_insert (d_ls s') = ls_insert (d_ls s)
  /\ ls_highwater (d_ls s') = ls_highwater (d_ls s).
Proof.
  intros level strategy s. cbv zeta. unfold params_set.
  destruct (negb (Z.eqb (dg_level (d_cfg s)) level));
    [destruct ((Z.eqb (dg_level (d_cfg s)) 0) && negb (Z.eqb (ts_matches (d_ts s)) 0));
       [destruct (Z.eqb (ts_matches (d_ts s)) 1)|]|];
    cbn; repeat split.
Qed.

(** The new configuration: the asked level (with -1 read as 6) and strategy, and that level's four numbers. *)
Lemma params_set_cfg : forall level strategy s,
  let g' := d_cfg (params_set level strategy s) in
  dg_level g' = level /\ dg_strategy g' = strategy
  /\ (dg_level (d_cfg s) <> level ->
      dg_good_match g' = cfg_good_length level /\ dg_max_lazy_match g' = cfg_max_lazy level
      /\ dg_nice_match g' = cfg_nice_length level /\ dg_max_chain_length g' = cfg_max_chain level).
Proof.
  intros level strategy s. cbv zeta. unfold params_set.
  destruct (Z.eqb (dg_level (d_cfg s)) level) eqn:E; cbn [negb].
  - apply Z.eqb_eq in E. cbn. split; [exact E|]. split; [reflexivity|]. intros N. contradiction.
  - destruct ((Z.eqb (dg_level (d_cfg s)) 0) && negb (Z.eqb (ts_matches (d_ts s)) 0)); cbn; repeat split.
Qed.

(** Asking for the current level and strategy changes nothing: no flush ([func] and the strategy are equal) and no
    level change.  (gzio's gzsetparams returns before calling it then; this is the model-side check.) *)
Lemma deflate_params_same : forall s,
  0 <= dg_level (d_cfg s) <= 9 -> 0 <= dg_strategy (d_cfg s) <= Z_FIXED ->
  deflate_params (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) s
  = DfRet Z_OK (params_set (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) s).
Proof.
  intros s HL HS. unfold deflate_params.
  replace (Z.eqb (dg_level (d_cfg s)) (-1)) with false by (symmetry; apply Z.eqb_neq; lia).
  replace ((Z.ltb (dg_level (d_cfg s)) 0) || (Z.ltb 9 (dg_level (d_cfg s))) || (Z.ltb (dg_strategy (d_cfg s)) 0)
           || (Z.ltb Z_FIXED (dg_strategy (d_cfg s)))) with false
    by (unfold Z_FIXED in *; symmetry; repeat rewrite Bool.orb_false_iff; repeat split; apply Z.ltb_ge; lia).
  rewrite Z.eqb_refl. cbn [negb orb andb].
  destruct (cfg_func (dg_level (d_cfg s))); reflexivity.
Qed.

(** ... and [params_set] at the current level and strategy is the identity on every field but [d_cfg], whose
    fields are equal (an eta-expanded record). *)
Lemma params_set_same_cfg : forall s,
  let s' := params_set (dg_level (d_cfg s)) (dg_strategy (d_cfg s)) s in
  d_cfg s' = d_cfg s /\ d_ts s' = d_ts s /\ d_ls s' = d_ls s /\ d_strm s' = d_strm s.
Proof.
  intros s. cbv zeta. unfold params_set. rewrite Z.eqb_refl. cbn [negb].
  destruct s as [[] ? ? ? ? ? ?]; cbn. repeat split.
Qed.
