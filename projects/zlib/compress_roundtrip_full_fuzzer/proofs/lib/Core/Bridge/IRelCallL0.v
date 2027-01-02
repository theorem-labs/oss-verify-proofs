(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallL0 — J2-M4 at level 0: the r3 statements, OPTION B (pc-inflate,           ;               
             picked B)

    r2 ([IRelCallR2]) says nothing at level 0: its S5 premise [em_core_b] contains em_core's [ec_level : 1 <= level].
    r3 widens both sides of the between-call relation:
    - RT: [mt_inv t \/ fin_inv t] becomes [rt_bi t], which adds the level-0 forms [mt0_inv t] / [fin0_inv t];
    - S5: [em_core_b s] becomes [em_core_bl s] = [em_core_b s \/ em_core_b0 s].
    M4a and M4b take the same widening.

    [mt0_inv t] (RT, level 0) is [mt_inv] of the state with the matcher fields reset ([rt_idle]: head / prev NIL,
    match_start / match_available / prev_match 0, match_length / prev_length MIN_MATCH - 1), plus lookahead 0, plus the
    hash chains as [matches] says ([chain_m]).  Why:
    - deflate_stored slides the window ([strstart -= w_size]) without sliding the chains; zlib counts the slide in
      [matches] instead, and deflateParams slides (matches = 1) or clears (matches = 2) the chains when it LEAVES
      level 0.  So at level 0 a chain entry may sit at or above [strstart], against [mt_inv]'s [ms_chain_ok];
      [chain_m] is the bound that survives: below [strstart] at matches 0, below [strstart + w_size] at matches 1,
      nothing at matches 2.
    - the other matcher fields are never read at level 0 and may be stale from the level before (gzsetparams), where
      a slide can break mt_inv's [mt_slid] / [mt_ma] / [mt_fast] / [mt_pend] readings of them.
    deflateParams entering level 0 from mt_inv (its Z_BLOCK flush leaves matches 0 and lookahead 0) gives mt0_inv.

    [mt0_inv] also keeps [0 <= block_start] and [insert <= w_size], which deflate_stored's own pair needs
    ([DStKit.sti]); deflateParams' Z_BLOCK flush leaves both.  At level 0, [rt_bi] admits only the level-0 forms.

    [em_core_b0 s] (S5, level 0): every em_core_b fact but the level ([em_core_b] of the same state at level 1), no
    symbols, no bits pending.

    Statements and the small proofs only (L1); the level-0 step [M4b_call_l0] is L2-L6. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallE Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallH Core.Bridge.IRelCallB
  Core.Bridge.IRelCallD Core.Bridge.IRelCallHG Core.Bridge.IRelCallT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallF Core.Bridge.IRelCallR2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
Import ListNotations.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  RT at level 0                                                         *)
(* ------------------------------------------------------------------------- *)

(** The matcher fields reset to what lm_init leaves (head / prev NIL). *)
Definition rt_idle (t : RtDeflate14.DSt) : RtDeflate14.DSt :=
  RtDeflate14.setD_ls (RtDeflate14.setL_head (fun _ => RtDeflate14.NIL) (RtDeflate14.setL_prev (fun _ =>
    RtDeflate14.NIL)
    (RtDeflate14.setL_matchstart 0 (RtDeflate14.setL_matchavail 0 (RtDeflate14.setL_prevmatch 0
      (RtDeflate14.setL_matchlen (Chunk.MIN_MATCH - 1) (RtDeflate14.setL_prevlen (Chunk.MIN_MATCH - 1) (RtDeflate14.d_ls
        t)))))))) t.

(** The hash chains as [matches] (deflate_stored's pending-slide count) says. *)
Definition chain_m (t : RtDeflate14.DSt) : Prop :=
  let g := RtDeflate14.d_cfg t in let l := RtDeflate14.d_ls t in let m := PngModel.Trees.ts_matches (RtDeflate14.d_ts t)
    in
  0 <= m <= 2
  /\ (m = 0 -> MsDefs.ms_chain_ok g l)
  /\ (m = 1 -> MsDefs.ms_chain_ok g (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart l + Chunk.dg_w_size g) l)).

Record mt0_inv_g (w m : Z) (t : RtDeflate14.DSt) : Prop := mkMt0G {
  m0g_level : Chunk.dg_level (RtDeflate14.d_cfg t) = 0;
  m0g_la    : RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0;
  m0g_idle  : mt_inv_g w m (rt_idle t);
  m0g_chain : chain_m t;
  m0g_bs    : 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t);
  m0g_ins   : RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Chunk.dg_w_size (RtDeflate14.d_cfg t);
  m0g_ma    : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0;
  m0g_ml    : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH;
  m0g_pl    : 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH }.

Record mt0_inv (t : RtDeflate14.DSt) : Prop := mkMt0 {
  m0_level : Chunk.dg_level (RtDeflate14.d_cfg t) = 0;
  m0_la    : RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0;
  m0_idle  : mt_inv (rt_idle t);
  m0_chain : chain_m t;
  (* what deflate_stored's own pair needs besides ([DStKit.sti]'s [si_bs] / [si_ins]); both hold after
     deflateParams' Z_BLOCK flush (block_start = strstart; insert < MIN_MATCH) *)
  m0_bs    : 0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t);
  m0_ins   : RtDeflate14.ls_insert (RtDeflate14.d_ls t) <= Chunk.dg_w_size (RtDeflate14.d_cfg t);
  (* r4 (2), J2-M6: what 0 -> k needs of the matcher fields deflate_stored never writes (deflateParams resets none of
     them; deflate_slow's first trip reads match_available) *)
  m0_ma    : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0;
  m0_ml    : 0 <= RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH;
  m0_pl    : 0 <= RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH }.

(** After the trailer, at level 0 ([fin_inv] over [mt0_inv]).  Wrap 2 (env81,        (a)       ): the trailer
    negates the wrap, -1 (zlib) or -2 (gzip); [mt0_inv] holds with the wrap put back. *)
Definition fin0_inv_g (w m : Z) (t : RtDeflate14.DSt) : Prop :=
  fin_wrap (RtDeflate14.d_wrap t) /\ RtDeflate14.d_status t = RtDeflate14.FINISH_STATE /\ RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) = 0
  /\ mt0_inv_g w m (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t).

Definition fin0_inv (t : RtDeflate14.DSt) : Prop :=
  (RtDeflate14.d_wrap t = -1 \/ RtDeflate14.d_wrap t = -2) /\ RtDeflate14.d_status t = RtDeflate14.FINISH_STATE /\
    RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0
  /\ mt0_inv (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t).

(** RT's side of the between-call relation, r3: r2's forms at levels 1-9, the level-0 forms at level 0. *)
Definition rt_bi_g (w m : Z) (t : RtDeflate14.DSt) : Prop :=
  ((mt_inv_g w m t \/ fin_inv_g w m t) /\ 1 <= Chunk.dg_level (RtDeflate14.d_cfg t)) \/ mt0_inv_g w m t \/ fin0_inv_g w
    m t.

Definition rt_bi (t : RtDeflate14.DSt) : Prop :=
  ((mt_inv t \/ fin_inv t) /\ 1 <= Chunk.dg_level (RtDeflate14.d_cfg t)) \/ mt0_inv t \/ fin0_inv t.

(* ------------------------------------------------------------------------- *)
(* 2.  S5 at level 0                                                         *)
(* ------------------------------------------------------------------------- *)

Record em_core_b0 (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := {
  e0_level : ubsan_halts.Z.DeflateState.ds_level s = 0;
  e0_core  : em_core_b (ubsan_halts.Z.DeflateState.set_level s 1);
  e0_sym   : ubsan_halts.Z.DeflateState.ds_sym_next s = 0;
  (* r4 (3), J2-M6: up to 7 bits pending (a level-k Z_BLOCK leaves them before deflateParams goes to level 0) *)
  e0_biv   : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7 }.

Lemma em_core_b0_to_w : forall s, em_core_b0 s -> em_core_b0_w s.
Proof.
  intros s H. constructor;
    [exact (e0_level _ H)|exact (em_core_b_to_w _ (e0_core _ H))|exact (e0_sym _ H)|exact (e0_biv _ H)].
Qed.
Lemma em_core_b0_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_b0_w s -> em_core_b0 s.
Proof.
  intros s L H. constructor;
    [exact (e0w_level _ H)|exact (em_core_b_of_w (ubsan_halts.Z.DeflateState.set_level s 1) L (e0w_core _ H))|exact
      (e0w_sym _ H)
     |exact (e0w_biv _ H)].
Qed.
Definition em_core_bl (s : ubsan_halts.Z.DeflateState.deflate_state) : Prop := em_core_b s \/ em_core_b0 s.

Lemma em_core_bl_to_w : forall s, em_core_bl s -> em_core_bl_w s.
Proof. intros s [H|H]; [left; exact (em_core_b_to_w s H)|right; exact (em_core_b0_to_w s H)]. Qed.
Lemma em_core_bl_of_w : forall s, 2048 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s -> em_core_bl_w s -> em_core_bl s.
Proof.
  intros s L [H|H]; [left; exact (em_core_b_of_w s L H)|right; exact (em_core_b0_of_w s L H)].
Qed.
(* ------------------------------------------------------------------------- *)
(* 3.  The statements                                                        *)
(* ------------------------------------------------------------------------- *)

(** (a) r3: r2 with [rt_bi] for [mt_inv \/ fin_inv], premise and conclusion. *)
Lemma mt0_inv_to_g : forall t, mt0_inv t -> mt0_inv_g 15 8 t.
Proof.
  intros t H. constructor;
    [exact (m0_level _ H)|exact (m0_la _ H)|exact (mt_inv_to_g _ (m0_idle _ H))|exact (m0_chain _ H)
    |exact (m0_bs _ H)|exact (m0_ins _ H)|exact (m0_ma _ H)|exact (m0_ml _ H)|exact (m0_pl _ H)].
Qed.
Lemma mt0_inv_of_g : forall t, mt0_inv_g 15 8 t -> RtDeflate14.d_wrap t <> 0 -> mt0_inv t.
Proof.
  intros t H Hw.
  pose proof (m0g_idle _ _ _ H) as I.
  assert (Ew : RtDeflate14.d_wrap (rt_idle t) = RtDeflate14.d_wrap t) by reflexivity.
  pose proof (mtg_wrap _ _ _ I) as W.
  constructor;
    [exact (m0g_level _ _ _ H)|exact (m0g_la _ _ _ H)| |exact (m0g_chain _ _ _ H)
    |exact (m0g_bs _ _ _ H)|exact (m0g_ins _ _ _ H)|exact (m0g_ma _ _ _ H)|exact (m0g_ml _ _ _ H)
    |exact (m0g_pl _ _ _ H)].
  apply (proj2 (mt_inv_g_15_8 _)). split; [exact I|]. rewrite Ew in *. lia.
Qed.
Lemma rt_bi_to_g : forall t, rt_bi t -> rt_bi_g 15 8 t.
Proof.
  intros t [[[H|H] L]|[H|H]].
  - left. split; [left; exact (mt_inv_to_g _ H)|exact L].
  - left. split; [right|exact L]. destruct H as (Hw & Hs & Hl & Hm).
    split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|]. exact (mt_inv_to_g _ Hm).
  - right. left. exact (mt0_inv_to_g _ H).
  - right. right. destruct H as (Hw & Hs & Hl & Hm).
    split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|]. exact (mt0_inv_to_g _ Hm).
Qed.
Lemma rt_bi_of_g : forall t, rt_bi_g 15 8 t -> RtDeflate14.d_wrap t <> 0 -> rt_bi t.
Proof.
  intros t [[[H|H] L]|[H|H]] Hw.
  - left. split; [left|exact L]. apply (proj2 (mt_inv_g_15_8 _)). split; [exact H|].
    pose proof (mtg_wrap _ _ _ H). lia.
  - left. split; [right|exact L]. destruct H as (Hf & Hs & Hl & Hm).
    unfold fin_wrap in Hf. split; [lia|]. split; [exact Hs|]. split; [exact Hl|].
    apply (proj2 (mt_inv_g_15_8 _)). split; [exact Hm|].
    change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t)) with (- RtDeflate14.d_wrap t). lia.
  - right. left. exact (mt0_inv_of_g t H Hw).
  - right. right. destruct H as (Hf & Hs & Hl & Hm).
    unfold fin_wrap in Hf. split; [lia|]. split; [exact Hs|]. split; [exact Hl|].
    apply (mt0_inv_of_g _ Hm).
    change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t)) with (- RtDeflate14.d_wrap t). lia.
Qed.
(** (a) r3: r2 with [rt_bi_g gw gm] for [mt_inv_g gw gm \/ fin_inv_g gw gm], premise and conclusion. *)
Definition M4a_boundary_r3_g (gw gm : Z) : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> rt_bi_g gw gm t ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) + 2 ^ 16 < 2 ^ 32 ->
    RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) < 2 ^
      64 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ rt_bi_g gw gm (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao).

Definition M4a_boundary_r3 : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> rt_bi t ->
    call_entry (ubsan_halts.Z.DeflateState.ds_strm s) c (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao ->
    0 <= arr_len (ubsan_halts.Z.DeflateState.cs_input c) ->
    Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) + 2 ^ 16 < 2 ^ 32 ->
    RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) < 2 ^
      64 ->
    dst_rel (ubsan_halts.Z.DeflateState.set_strm s c) (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++
      extra) ao)
            (pre_out ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s))
            (pre_in ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s)) 0
              (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s)))
    /\ rt_bi (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao).

(** (b) at level 0: a level-0 state stays a level-0 state. *)
(** (b) at level 0: a level-0 state stays a level-0 state. *)
Definition M4b_call_l0_g (gw gm : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi_g gw gm t -> em_core_b0_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt0_inv_g gw gm t' \/ fin0_inv_g gw gm t') /\ em_core_b0_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Definition M4b_call_l0 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi t -> em_core_b0 s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

(** (b) r3: r2 with [rt_bi] and [em_core_bl]. *)
(** (b) r3: r2 with [rt_bi_g gw gm] and [em_core_bl_w]. *)
Definition M4b_call_r3_g (gw gm : Z) : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi_g gw gm t -> em_core_bl_w s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ rt_bi_g gw gm t' /\ em_core_bl_w (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

Definition M4b_call_r3 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi t -> em_core_bl s ->
    (ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.INIT_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.BUSY_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.FINISH_STATE \/
      ubsan_halts.Z.DeflateState.ds_status s = ubsan_halts.Z.DeflateState.GZIP_STATE) ->
    0 < ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) ->
    ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s) +
      ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RtDeflate14.deflate flush t = RtDeflate14.DfRet code t'
      /\ snd (ubsan_halts.Z.Deflate.deflate_core s flush) = code
      /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_core s flush)) t' pre_out pre_in
      /\ rt_bi t' /\ em_core_bl (fst (ubsan_halts.Z.Deflate.deflate_core s flush)).

(* ------------------------------------------------------------------------- *)
(* 4.  Small facts                                                           *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_b0_disjoint_g : forall s, em_core_b_w s -> em_core_b0_w s -> False.
Proof.
  intros s Hb H0. pose proof (em_core_b_level_g s Hb) as L. pose proof (e0w_level s H0) as E. lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply mt0_inv_to_g; eassumption)
  | (apply rt_bi_to_g; eassumption)
  | (apply em_core_b0_to_w; eassumption)
  | (apply em_core_bl_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma em_core_b_b0_disjoint : forall s, em_core_b s -> em_core_b0 s -> False.
Proof.
  intros. first [ eapply em_core_b_b0_disjoint_g; via_g_close
    | apply s5_geom_of_g; eapply em_core_b_b0_disjoint_g; via_g_close ].
Qed.

Lemma mt0_level_g : forall gw gm t, mt0_inv_g gw gm t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0.
Proof. intros gw gm t H. exact ((m0g_level _ _) t H). Qed.
Lemma mt0_level : forall t, mt0_inv t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0.
Proof.
  intros. first [ eapply (mt0_level_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (mt0_level_g 15 8); via_g_close ].
Qed.

Lemma fin0_level_g : forall gw gm t, fin0_inv_g gw gm t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0.
Proof. intros gw gm t (_ & _ & _ & H). exact ((m0g_level _ _) _ H). Qed.
Lemma fin0_level : forall t, fin0_inv t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0.
Proof.
  intros t (_ & _ & _ & H). exact (mt0_level _ H).
Qed.

(** At levels 1-9, [rt_bi] is r2's RT side; at level 0, the level-0 forms. *)
(** At levels 1-9, [rt_bi_g gw gm] is r2's RT side; at level 0, the level-0 forms. *)
Lemma rt_bi_l19_g : forall gw gm t, rt_bi_g gw gm t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> mt_inv_g gw gm t \/
  fin_inv_g gw gm t.
Proof.
  intros gw gm t [[H _]|[H|H]] L.
  - exact H.
  - pose proof ((mt0_level_g gw gm) t H). lia.
  - pose proof ((fin0_level_g gw gm) t H). lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma rt_bi_l19 : forall t, rt_bi t -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) -> mt_inv t \/ fin_inv t.
Proof.
  intros t H L.
  apply k3_mtfin_of_g; [exact (rt_bi_l19_g 15 8 t (rt_bi_to_g t H) L)|].
  destruct H as [[H _]|[H|H]];
    [exact (proj2 (k3_cfg_of_mtfin t H)) | pose proof (mt0_level t H) | pose proof (fin0_level t H)]; lia.
Qed.

Lemma rt_bi_l0_g : forall gw gm t, rt_bi_g gw gm t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0 -> mt0_inv_g gw gm t \/
  fin0_inv_g gw gm t.
Proof.
  intros gw gm t [[_ L]|[H|H]] E.
  - lia.
  - left; exact H.
  - right; exact H.
Qed.
(* Corollary of the general lemma above. *)
Lemma rt_bi_l0 : forall t, rt_bi t -> Chunk.dg_level (RtDeflate14.d_cfg t) = 0 -> mt0_inv t \/ fin0_inv t.
Proof.
  intros t H E.
  assert (Hw : RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2 \/ RtDeflate14.d_wrap t = -1 \/ RtDeflate14.d_wrap t
    = -2).
  { destruct H as [[_ L]|[H|H]]; [lia| |].
    - pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
      change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W. lia.
    - destruct H as (W & _). lia. }
  destruct (rt_bi_l0_g 15 8 t (rt_bi_to_g t H) E) as [G|G].
  - left. apply (mt0_inv_of_g t G). lia.
  - right. destruct G as (Fw & S & La & M). unfold fin_wrap in Fw.
    split; [lia|]. split; [exact S|]. split; [exact La|].
    apply (mt0_inv_of_g _ M). change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t)) with (-
      RtDeflate14.d_wrap t). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  (a) at r3                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rt_idle_next_call : forall t inp ao, rt_idle (next_call_rt t inp ao) = next_call_rt (rt_idle t) inp ao.
Proof. intros t inp ao. destruct t. reflexivity. Qed.

Lemma mt0_inv_next_call_g : forall gw gm t inp ao, mt0_inv_g gw gm t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt0_inv_g gw gm (next_call_rt t inp ao).
Proof.
  intros gw gm t inp ao [L A I C B N Ma Ml Pl] Hlen Hti. constructor.
  - exact L.
  - exact A.
  - rewrite rt_idle_next_call. exact ((mt_inv_next_call_g gw gm) (rt_idle t) inp ao I Hlen Hti).
  - exact C.
  - exact B.
  - exact N.
  - exact Ma.
  - exact Ml.
  - exact Pl.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt0_inv_next_call : forall t inp ao, mt0_inv t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt0_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao H Hlen Hti.
  pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
  change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W.
  apply (mt0_inv_of_g _ (mt0_inv_next_call_g 15 8 t inp ao (mt0_inv_to_g t H) Hlen Hti)).
  change (RtDeflate14.d_wrap (next_call_rt t inp ao)) with (RtDeflate14.d_wrap t). lia.
Qed.

Lemma fin0_inv_next_call_g : forall gw gm t inp ao, fin0_inv_g gw gm t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin0_inv_g gw gm (next_call_rt t inp ao).
Proof.
  intros gw gm t inp ao (W & S & L & M) Hlen Hti. split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact ((mt0_inv_next_call_g gw gm) (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t) inp ao M Hlen Hti).
Qed.
(* Corollary of the general lemma above. *)
Lemma fin0_inv_next_call : forall t inp ao, fin0_inv t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin0_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao H Hlen Hti.
  assert (G : fin0_inv_g 15 8 t).
  { destruct H as (Hw & Hs & Hl & Hm). split; [unfold fin_wrap; lia|]. split; [exact Hs|]. split; [exact Hl|].
    exact (mt0_inv_to_g _ Hm). }
  destruct H as (W & _).
  destruct (fin0_inv_next_call_g 15 8 t inp ao G Hlen Hti) as (_ & S & La & M).
  split; [exact W|]. split; [exact S|]. split; [exact La|].
  apply (mt0_inv_of_g _ M).
  change (RtDeflate14.d_wrap (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap (next_call_rt t inp ao)) (next_call_rt t inp
    ao)))
    with (- RtDeflate14.d_wrap t). lia.
Qed.

Theorem m4a_boundary_r3_g : forall gw gm, (M4a_boundary_r3_g gw gm).
Proof.
  intros gw gm s t pre_out pre_in c extra ao Hrel Hm Hce Hlen0 Hlen Hti.
  split; [exact (dst_rel_next_call s t pre_out pre_in c extra ao Hrel Hce Hlen0 Hlen)|].
  destruct Hm as [[[H|H] L]|[H|H]].
  - left; split; [left; exact ((mt_inv_next_call_g gw gm) _ _ ao H Hlen Hti) | exact L].
  - left; split; [right; exact ((fin_inv_next_call_g gw gm) _ _ ao H Hlen Hti) | exact L].
  - right; left; exact ((mt0_inv_next_call_g gw gm) _ _ ao H Hlen Hti).
  - right; right; exact ((fin0_inv_next_call_g gw gm) _ _ ao H Hlen Hti).
Qed.
(* Corollary of the general lemma above. *)
Theorem m4a_boundary_r3 : M4a_boundary_r3.
Proof.
  intros s t pre_out pre_in c extra ao Hrel Hm Hce Hlen0 Hlen Hti.
  destruct (m4a_boundary_r3_g 15 8 s t pre_out pre_in c extra ao Hrel (rt_bi_to_g t Hm) Hce Hlen0 Hlen Hti)
    as (D & B).
  split; [exact D|].
  apply (rt_bi_of_g _ B).
  change (RtDeflate14.d_wrap (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) ao)) with
    (RtDeflate14.d_wrap t).
  destruct Hm as [[[H|H] _]|[H|H]].
  - pose proof (proj2 (proj1 (mt_inv_g_15_8 t) H)). lia.
  - destruct H as (W & _). lia.
  - pose proof (proj2 (proj1 (mt_inv_g_15_8 _) (m0_idle _ H))) as W.
    change (RtDeflate14.d_wrap (rt_idle t)) with (RtDeflate14.d_wrap t) in W. lia.
  - destruct H as (W & _). lia.
Qed.

(** r3's (b) from r2's and the level-0 step. *)
(** r3's (b) from r2's and the level-0 step. *)
Theorem m4b_call_r3_of_l0_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> (M4b_call_l0_g gw gm) -> (M4b_call_r3_g gw gm).
Proof.
  intros gw gm EP L0 s t pre_out pre_in flush Hfl Hrel Hm [Hb|H0] Hst Hao Hroom.
  - destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    pose proof (em_core_b_level_g s Hb) as Ls.
    destruct ((m4b_call_r2_g gw gm EP) s t pre_out pre_in flush Hfl Hrel ((rt_bi_l19_g gw gm) t Hm ltac:(lia)) Hb Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [|left; exact E5].
    left. split; [exact E4|].
    destruct (dst_rel_geom _ _ _ _ E3) as (Hlev' & _). pose proof (em_core_b_level_g _ E5). lia.
  - destruct (L0 s t pre_out pre_in flush Hfl Hrel Hm H0 Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [destruct E4 as [E4|E4]; [right; left | right; right]; exact E4 | right; exact E5].
Qed.
(* Corollary of the general lemma above. *)
Theorem m4b_call_r3_of_l0 : M4b_call_l0 -> M4b_call_r3.
Proof.
  intros L0 s t pre_out pre_in flush Hfl Hrel Hm [Hb|H0] Hst Hao Hroom.
  - destruct (dst_rel_geom _ _ _ _ Hrel) as (Hlev & _).
    pose proof (em_core_b_level s Hb) as Ls.
    destruct (m4b_call_r2 s t pre_out pre_in flush Hfl Hrel (rt_bi_l19 t Hm ltac:(lia)) Hb Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [|left; exact E5].
    left. split; [exact E4|].
    destruct (dst_rel_geom _ _ _ _ E3) as (Hlev' & _). pose proof (em_core_b_level _ E5). lia.
  - destruct (L0 s t pre_out pre_in flush Hfl Hrel Hm H0 Hst Hao Hroom)
      as (code & t' & E1 & E2 & E3 & E4 & E5).
    exists code, t'. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
    split; [destruct E4 as [E4|E4]; [right; left | right; right]; exact E4 | right; exact E5].
Qed.
