(** * Bridge.IRelCallL0 — J2-M4 at level 0: the r3 statements, OPTION B (pc-inflate, 2026-11-03;
      01:21Z picked B)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCall IRelCallF IRelCallR2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.Risk Require MsDefs.
Import ListNotations.
Local Open Scope Z_scope.

Module RMs := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.Risk.MsDefs.

(* ------------------------------------------------------------------------- *)
(* 1.  RT at level 0                                                         *)
(* ------------------------------------------------------------------------- *)

(** The matcher fields reset to what lm_init leaves (head / prev NIL). *)
Definition rt_idle (t : RD.DSt) : RD.DSt :=
  RD.setD_ls (RD.setL_head (fun _ => RD.NIL) (RD.setL_prev (fun _ => RD.NIL)
    (RD.setL_matchstart 0 (RD.setL_matchavail 0 (RD.setL_prevmatch 0
      (RD.setL_matchlen (RC.MIN_MATCH - 1) (RD.setL_prevlen (RC.MIN_MATCH - 1) (RD.d_ls t)))))))) t.

(** The hash chains as [matches] (deflate_stored's pending-slide count) says. *)
Definition chain_m (t : RD.DSt) : Prop :=
  let g := RD.d_cfg t in let l := RD.d_ls t in let m := RT.ts_matches (RD.d_ts t) in
  0 <= m <= 2
  /\ (m = 0 -> RMs.ms_chain_ok g l)
  /\ (m = 1 -> RMs.ms_chain_ok g (RD.setL_strstart (RD.ls_strstart l + RC.dg_w_size g) l)).

Record mt0_inv (t : RD.DSt) : Prop := mkMt0 {
  m0_level : RC.dg_level (RD.d_cfg t) = 0;
  m0_la    : RD.ls_lookahead (RD.d_ls t) = 0;
  m0_idle  : mt_inv (rt_idle t);
  m0_chain : chain_m t;
  (* what deflate_stored's own pair needs besides ([DStKit.sti]'s [si_bs] / [si_ins]); both hold after
     deflateParams' Z_BLOCK flush (block_start = strstart; insert < MIN_MATCH) *)
  m0_bs    : 0 <= RD.ls_blockstart (RD.d_ls t);
  m0_ins   : RD.ls_insert (RD.d_ls t) <= RC.dg_w_size (RD.d_cfg t);
  (* r4 (2), J2-M6: what 0 -> k needs of the matcher fields deflate_stored never writes (deflateParams resets none of
     them; deflate_slow's first trip reads match_available) *)
  m0_ma    : RD.ls_matchavail (RD.d_ls t) = 0;
  m0_ml    : 0 <= RD.ls_matchlen (RD.d_ls t) < RC.MIN_MATCH;
  m0_pl    : 0 <= RD.ls_prevlen (RD.d_ls t) < RC.MIN_MATCH }.

(** After the trailer, at level 0 ([fin_inv] over [mt0_inv]).  Wrap 2 (env81, ruling (a) 03:29Z): the trailer
    negates the wrap, -1 (zlib) or -2 (gzip); [mt0_inv] holds with the wrap put back. *)
Definition fin0_inv (t : RD.DSt) : Prop :=
  (RD.d_wrap t = -1 \/ RD.d_wrap t = -2) /\ RD.d_status t = RD.FINISH_STATE /\ RD.ls_lookahead (RD.d_ls t) = 0
  /\ mt0_inv (RD.setD_wrap (- RD.d_wrap t) t).

(** RT's side of the between-call relation, r3: r2's forms at levels 1-9, the level-0 forms at level 0. *)
Definition rt_bi (t : RD.DSt) : Prop :=
  ((mt_inv t \/ fin_inv t) /\ 1 <= RC.dg_level (RD.d_cfg t)) \/ mt0_inv t \/ fin0_inv t.

(* ------------------------------------------------------------------------- *)
(* 2.  S5 at level 0                                                         *)
(* ------------------------------------------------------------------------- *)

Record em_core_b0 (s : DS.deflate_state) : Prop := {
  e0_level : DS.ds_level s = 0;
  e0_core  : em_core_b (DS.set_level s 1);
  e0_sym   : DS.ds_sym_next s = 0;
  (* r4 (3), J2-M6: up to 7 bits pending (a level-k Z_BLOCK leaves them before deflateParams goes to level 0) *)
  e0_biv   : 0 <= DS.ds_bi_valid s <= 7 }.

Definition em_core_bl (s : DS.deflate_state) : Prop := em_core_b s \/ em_core_b0 s.

(* ------------------------------------------------------------------------- *)
(* 3.  The statements                                                        *)
(* ------------------------------------------------------------------------- *)

(** (a) r3: r2 with [rt_bi] for [mt_inv \/ fin_inv], premise and conclusion. *)
Definition M4a_boundary_r3 : Prop :=
  forall s t pre_out pre_in c extra ao,
    dst_rel s t pre_out pre_in -> rt_bi t ->
    call_entry (DS.ds_strm s) c (RD.zs_in (RD.d_strm t) ++ extra) ao ->
    0 <= arr_len (DS.cs_input c) ->
    Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 32 ->
    RD.zs_totalin (RD.d_strm t) + Chunk.zlen (RD.zs_in (RD.d_strm t) ++ extra) < 2 ^ 64 ->
    dst_rel (DS.set_strm s c) (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao)
            (pre_out ++ DS.cs_output (DS.ds_strm s))
            (pre_in ++ arr_slice (DS.cs_input (DS.ds_strm s)) 0 (DS.cs_next_in (DS.ds_strm s)))
    /\ rt_bi (next_call_rt t (RD.zs_in (RD.d_strm t) ++ extra) ao).

(** (b) at level 0: a level-0 state stays a level-0 state. *)
Definition M4b_call_l0 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi t -> em_core_b0 s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ (mt0_inv t' \/ fin0_inv t') /\ em_core_b0 (fst (SDfl.deflate_core s flush)).

(** (b) r3: r2 with [rt_bi] and [em_core_bl]. *)
Definition M4b_call_r3 : Prop :=
  forall s t pre_out pre_in flush,
    (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    dst_rel s t pre_out pre_in -> rt_bi t -> em_core_bl s ->
    (DS.ds_status s = DS.INIT_STATE \/ DS.ds_status s = DS.BUSY_STATE \/ DS.ds_status s = DS.FINISH_STATE \/ DS.ds_status s = DS.GZIP_STATE) ->
    0 < DS.cs_avail_out (DS.ds_strm s) ->
    DS.cs_total_out (DS.ds_strm s) + DS.cs_avail_out (DS.ds_strm s) + 2 ^ 17 < 2 ^ 64 ->
    exists code t', RD.deflate flush t = RD.DfRet code t'
      /\ snd (SDfl.deflate_core s flush) = code
      /\ dst_rel (fst (SDfl.deflate_core s flush)) t' pre_out pre_in
      /\ rt_bi t' /\ em_core_bl (fst (SDfl.deflate_core s flush)).

(* ------------------------------------------------------------------------- *)
(* 4.  Small facts                                                           *)
(* ------------------------------------------------------------------------- *)

Lemma em_core_b_b0_disjoint : forall s, em_core_b s -> em_core_b0 s -> False.
Proof.
  intros s Hb H0. pose proof (em_core_b_level s Hb) as L. pose proof (e0_level s H0) as E. lia.
Qed.

Lemma mt0_level : forall t, mt0_inv t -> RC.dg_level (RD.d_cfg t) = 0.
Proof. intros t H. exact (m0_level t H). Qed.

Lemma fin0_level : forall t, fin0_inv t -> RC.dg_level (RD.d_cfg t) = 0.
Proof. intros t (_ & _ & _ & H). exact (m0_level _ H). Qed.

(** At levels 1-9, [rt_bi] is r2's RT side; at level 0, the level-0 forms. *)
Lemma rt_bi_l19 : forall t, rt_bi t -> 1 <= RC.dg_level (RD.d_cfg t) -> mt_inv t \/ fin_inv t.
Proof.
  intros t [[H _]|[H|H]] L.
  - exact H.
  - pose proof (mt0_level t H). lia.
  - pose proof (fin0_level t H). lia.
Qed.

Lemma rt_bi_l0 : forall t, rt_bi t -> RC.dg_level (RD.d_cfg t) = 0 -> mt0_inv t \/ fin0_inv t.
Proof.
  intros t [[_ L]|[H|H]] E.
  - lia.
  - left; exact H.
  - right; exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  (a) at r3                                                             *)
(* ------------------------------------------------------------------------- *)

Lemma rt_idle_next_call : forall t inp ao, rt_idle (next_call_rt t inp ao) = next_call_rt (rt_idle t) inp ao.
Proof. intros t inp ao. destruct t. reflexivity. Qed.

Lemma mt0_inv_next_call : forall t inp ao, mt0_inv t ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen inp < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> mt0_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao [L A I C B N Ma Ml Pl] Hlen Hti. constructor.
  - exact L.
  - exact A.
  - rewrite rt_idle_next_call. exact (mt_inv_next_call (rt_idle t) inp ao I Hlen Hti).
  - exact C.
  - exact B.
  - exact N.
  - exact Ma.
  - exact Ml.
  - exact Pl.
Qed.

Lemma fin0_inv_next_call : forall t inp ao, fin0_inv t ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen inp < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> fin0_inv (next_call_rt t inp ao).
Proof.
  intros t inp ao (W & S & L & M) Hlen Hti. split; [exact W|]. split; [exact S|]. split; [exact L|].
  exact (mt0_inv_next_call (RD.setD_wrap (- RD.d_wrap t) t) inp ao M Hlen Hti).
Qed.

Theorem m4a_boundary_r3 : M4a_boundary_r3.
Proof.
  intros s t pre_out pre_in c extra ao Hrel Hm Hce Hlen0 Hlen Hti.
  split; [exact (dst_rel_next_call s t pre_out pre_in c extra ao Hrel Hce Hlen0 Hlen)|].
  destruct Hm as [[[H|H] L]|[H|H]].
  - left; split; [left; exact (mt_inv_next_call _ _ ao H Hlen Hti) | exact L].
  - left; split; [right; exact (fin_inv_next_call _ _ ao H Hlen Hti) | exact L].
  - right; left; exact (mt0_inv_next_call _ _ ao H Hlen Hti).
  - right; right; exact (fin0_inv_next_call _ _ ao H Hlen Hti).
Qed.

(** r3's (b) from r2's and the level-0 step. *)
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
