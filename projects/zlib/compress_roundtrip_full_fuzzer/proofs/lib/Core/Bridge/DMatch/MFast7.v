(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DMatch.MFast7 — group M: pair D14, the whole [deflate_fast]
    ([m_deflate_fast]).

    The loop ([m_fast_loop]): S5's [deflate_fast_loop] against RT's
    [df_loop], trip by trip through [MFast6.m_fast_step].  The measure
    [msr = zlen zs_in + lookahead] goes down on every trip that continues,
    and both fuels start above it (S5: [lookahead + avail_in + 1], RT:
    [zlen zs_in + lookahead + 2]), so neither model runs out of fuel.

    The tail ([m_fast_tail]): S5's [set_insert] and [deflate_tail] against
    RT's [ds_tail flush false true]; the flush part ([m_tail_core]) is
    shared with deflate_slow. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4
  Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3
  Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MBasic Core.Bridge.DMatch.MLz Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The loop                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma msr_nonneg_g : forall gw gm t, mt_inv_g gw gm t -> 0 <= msr t.
Proof.
  intros gw gm t Hm. pose proof (RiskIface.mi_look _ ((mtg_ms _ _) t Hm)). unfold msr, Chunk.zlen. lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma msr_nonneg : forall t, mt_inv t -> 0 <= msr t.
Proof.
  intros. first [ eapply (msr_nonneg_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (msr_nonneg_g 15 8); via_g_close ].
Qed.

Definition floop_rel_g (gw gm : Z) (po pi : list Z) (r5 : ubsan_halts.Z.DeflateState.deflate_state * option
  ubsan_halts.Z.DeflateLz.block_state)
    (rr : option RtDeflate14.BlockState * RtDeflate14.DSt) : Prop :=
  match r5, rr with
  | (s', None), (None, t') => dst_rel s' t' po pi /\ mt_inv_g gw gm t' /\ em_inv_w s'
  | (s', Some bs), (Some bs', t') =>
      bs_of bs = bs' /\ dst_rel s' t' po pi /\ mt_inv_g gw gm t'
      /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') <> 0 -> em_inv_w s')
  | _, _ => False
  end.

Definition floop_rel (po pi : list Z) (r5 : ubsan_halts.Z.DeflateState.deflate_state * option
  ubsan_halts.Z.DeflateLz.block_state)
    (rr : option RtDeflate14.BlockState * RtDeflate14.DSt) : Prop :=
  match r5, rr with
  | (s', None), (None, t') => dst_rel s' t' po pi /\ mt_inv t' /\ em_inv s'
  | (s', Some bs), (Some bs', t') =>
      bs_of bs = bs' /\ dst_rel s' t' po pi /\ mt_inv t'
      /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s') <> 0 -> em_inv s')
  | _, _ => False
  end.

Theorem m_fast_loop_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  (floop_rel_g gw gm) po pi (ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush) (RtDeflate14.df_loop m flush t).
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hlev Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_fast_step_g gw gm EP) s t po pi flush Hd Hm He Hlev) as Hs.
  cbn [ubsan_halts.Z.DeflateBlk.deflate_fast_loop RtDeflate14.df_loop].
  destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_body s flush) as [s' [| |bs]];
    destruct (RtDeflate14.df_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; [rewrite H5; exact Hlev | lia | lia].
  - exact Hs.
  - exact Hs.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fast_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush) (RtDeflate14.df_loop m flush t).
Proof.
  intros n m s t po pi flush Hd Hm He Hlev Hn Hmm.
  pose proof (m_fast_loop_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hlev Hn Hmm) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RtDeflate14.d_cfg u = RtDeflate14.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg u) = RtDeflate14.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_df_loop m flush t) as Cf.
  revert G Cf. destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_loop n s flush) as [s' [bs|]];
    destruct (RtDeflate14.df_loop m flush t) as [[bs'|] t']; cbn [floop_rel_g floop_rel snd]; intros G Cf; try exact G.
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  mt_inv across the tail                                                *)
(* ------------------------------------------------------------------------- *)

(** A step that changes only [insert], [block_start] (to [strstart]) and
    [match_available] (to 0) of RT's window state keeps [mt_inv]. *)
(** A step that changes only [insert], [block_start] (to [strstart]) and
    [match_available] (to 0) of RT's window state keeps [mt_inv_g gw gm]. *)
Lemma mt_inv_lsonly_g : forall gw gm t t',
  mt_inv_g gw gm t -> rt_frame t t' ->
  RtDeflate14.ls_window (RtDeflate14.d_ls t') = RtDeflate14.ls_window (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_prev (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) \/
    RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 0 ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') = RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_highwater (RtDeflate14.d_ls t') = RtDeflate14.ls_highwater (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t') <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t') ->
  (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
   \/ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') <=
     RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  (* B4: the block's reach after the step (a flush, an insert reset, the tail's pending literal) *)
  blk_ok t' ->
  mt_inv_g gw gm t'.
Proof.
  intros gw gm t t' Hm FR Ew Eh Ep Es El Ez Ea Eml Epl Ems Ehw Hins Hbs Hbk.
  pose proof ((mtg_ms _ _) t Hm) as Hms. pose proof FR as [F1 F2 F3 F4 F5].
  assert (Hms' : RiskIface.ms_inv t').
  { destruct Hms as [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10].
    unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl in C1.
    constructor; unfold MsDefs.ms_chain_ok, MsDefs.ms_prev_cl; rewrite ?F1, ?Eh, ?Ep, ?Es, ?El, ?Ez;
      try assumption.
    rewrite Es in Hins. exact Hins. }
  apply ((mt_inv_trip_g gw gm) t t' Hm Hms').
  - intros Hq. rewrite F1 in Hq. pose proof ((mtg_fast _ _) t Hm Hq) as HF.
    unfold MsDefs.ms_fast_inv in *. rewrite Eml, Epl. exact HF.
  - intros Hq. rewrite F1 in Hq. pose proof ((mtg_slow _ _) t Hm Hq) as HS.
    unfold MsDefs.ms_slow_inv in *. rewrite Eml, El, Es, Ems, F1. exact HS.
  - exact FR.
  - exact Ew.
  - exact Ehw.
  - destruct Ea as [Ea|Ea]; rewrite Ea; [rewrite Es; exact ((mtg_ma _ _) t Hm) | left; reflexivity].
  - rewrite Eml. exact (proj1 ((mtg_ml _ _) t Hm)).
  - rewrite Epl. exact (proj2 ((mtg_ml _ _) t Hm)).
  - rewrite Es, El. reflexivity.
  - rewrite Es. lia.
  - exact Hbs.
  - intros Hq. left. split; [exact Ems | rewrite <- Eml; exact Hq].
  - rewrite Eml, Es. exact ((mtg_pend _ _) t Hm).
  - exact Hbk.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_lsonly : forall t t',
  mt_inv t -> rt_frame t t' ->
  RtDeflate14.ls_window (RtDeflate14.d_ls t') = RtDeflate14.ls_window (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_head (RtDeflate14.d_ls t') = RtDeflate14.ls_head (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_prev (RtDeflate14.d_ls t') = RtDeflate14.ls_prev (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t') = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t') = RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t') = RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) \/
    RtDeflate14.ls_matchavail (RtDeflate14.d_ls t') = 0 ->
  RtDeflate14.ls_matchlen (RtDeflate14.d_ls t') = RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_prevlen (RtDeflate14.d_ls t') = RtDeflate14.ls_prevlen (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_matchstart (RtDeflate14.d_ls t') = RtDeflate14.ls_matchstart (RtDeflate14.d_ls t) ->
  RtDeflate14.ls_highwater (RtDeflate14.d_ls t') = RtDeflate14.ls_highwater (RtDeflate14.d_ls t) ->
  0 <= RtDeflate14.ls_insert (RtDeflate14.d_ls t') <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t') ->
  (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') = RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)
   \/ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t') <=
     RtDeflate14.ls_strstart (RtDeflate14.d_ls t')) ->
  blk_ok t' ->
  mt_inv t'.
Proof.
  intros t t' Hm Fr. intros.
  apply (mt_inv_of_g_frame t t' Hm Fr).
  apply (mt_inv_lsonly_g 15 8 t t' (mt_inv_to_g t Hm) Fr); assumption.
Qed.

Lemma mt_inv_set_insert_g : forall gw gm t v,
  mt_inv_g gw gm t -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  mt_inv_g gw gm (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t).
Proof.
  intros gw gm t v Hm Hv. apply ((mt_inv_lsonly_g gw gm) t _ Hm); try (constructor; reflexivity). exact Hv.
  (* B4: insert is not read by the block field *)
  exact (blk_ok_ls t _ eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 ((mtg_blk _ _) t Hm))).
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_set_insert : forall t v,
  mt_inv t -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  mt_inv (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t).
Proof.
  intros t v Hm Hv. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_inv_set_insert_g 15 8 t v (mt_inv_to_g t Hm) Hv) | exact (mt_wrap t Hm)].
Qed.

Lemma mt_inv_flush_block_g : forall gw gm last t, mt_inv_g gw gm t -> mt_inv_g gw gm (snd (RtDeflate14.flush_block last
  t)).
Proof.
  intros gw gm last t Hm. destruct (rt_fb_frame last t) as [FR FL].
  pose proof (RiskIface.mi_ins _ ((mtg_ms _ _) t Hm)) as Hi.
  apply ((mt_inv_lsonly_g gw gm) t _ Hm); try (rewrite FL; reflexivity); try (left; rewrite FL; reflexivity).
  - exact FR.
  - rewrite FL. exact Hi.
  - right. rewrite FL. rt_ls. lia.
  - (* B4: right after the flush *)
    pose proof (RiskIface.mi_winsize _ ((mtg_ms _ _) t Hm)) as Wz. pose proof (RiskIface.mi_wsize _ ((mtg_ms _ _) t Hm))
      as Wsz.
    pose proof ((mtg_ma _ _) t Hm) as Hma.
    apply blk_ok_flushed; [apply rt_fb_symnext | rewrite FL; rt_ls; lia | rewrite FL; rt_ls; lia].
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_flush_block : forall last t, mt_inv t -> mt_inv (snd (RtDeflate14.flush_block last t)).
Proof.
  intros last t Hm. destruct (rt_fb_frame last t) as [FF _].
  exact (mt_inv_of_g_frame t _ Hm FF (mt_inv_flush_block_g 15 8 last t (mt_inv_to_g t Hm))).
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The tail                                                              *)
(* ------------------------------------------------------------------------- *)

(** RT's [ds_tail] after its pending literal and its [insert] update. *)
Definition rt_tail_core (flush : Z) (s2 : RtDeflate14.DSt) : RtDeflate14.BlockState * RtDeflate14.DSt :=
  if Z.eqb flush Base.Z_FINISH then
    match RtDeflate14.flush_block 1 s2 with
    | (Some bs, s3) => (bs, s3)
    | (None, s3) => (RtDeflate14.FinishDone, s3)
    end
  else if negb (Z.eqb (PngModel.Trees.ts_symnext (RtDeflate14.d_ts s2)) 0) then
    match RtDeflate14.flush_block 0 s2 with
    | (Some bs, s3) => (bs, s3)
    | (None, s3) => (RtDeflate14.BlockDone, s3)
    end
  else (RtDeflate14.BlockDone, s2).

Lemma rt_tail_fast_shape : forall flush t,
  RtDeflate14.ds_tail flush false true t
  = rt_tail_core flush
      (RtDeflate14.setD_ls (RtDeflate14.setL_insert (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t))
        (Chunk.MIN_MATCH - 1)
                                   then RtDeflate14.ls_strstart (RtDeflate14.d_ls t) else Chunk.MIN_MATCH - 1)
                                  (RtDeflate14.d_ls t)) t).
Proof. intros flush t. reflexivity. Qed.

Lemma em_inv_of_sym0_g : forall s, em_core_w s -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> em_inv_w s.
Proof.
  intros s He E. split; [exact He|]. pose proof (ecw_sn s He) as A. pose proof (ecw_nsym s He) as B. pose proof (ecw_lbs s He) as C. lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_inv_of_sym0 : forall s, em_core s -> ubsan_halts.Z.DeflateState.ds_sym_next s = 0 -> em_inv s.
Proof.
  intros s Hc H0. apply em_inv_of_w; [exact (proj1 (ec_lbs _ Hc))|].
  exact (em_inv_of_sym0_g s (em_core_w_of s Hc) H0).
Qed.

(** From group D's [em_core] alone: the tail runs after a pending literal
    may have filled the symbol buffer. *)
(** From group D's [em_core_w] alone: the tail runs after a pending literal
    may have filled the symbol buffer. *)
Theorem m_tail_core_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_core_w s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s flush)) = fst (rt_tail_core flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s flush)) (snd (rt_tail_core flush t)) po pi
  /\ mt_inv_g gw gm (snd (rt_tail_core flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  assert (Hlb : 2 ^ (gm + 6) <= ubsan_halts.Z.DeflateState.ds_lit_bufsize s) by (rewrite ((sgg_lit_bufsize _ _) _
    ((m_s5_geom_g gw gm) s t (proj1 Hd) Hm)); lia).
  pose proof Hd as (_ & _ & _ & (Hsn & _) & _).
  unfold ubsan_halts.Z.DeflateBlk.deflate_tail, rt_tail_core. unfold Z_FINISH, Base.Z_FINISH.
  destruct (Z.eqb flush 4).
  - destruct ((ep_fb _ EP) s t po pi 1 Hd He Hlb ((m_fb_lz_g gw gm) t Hm) ltac:(lia)) as (Y1 & Y2 & Y3).
    pose proof ((mt_inv_flush_block_g gw gm) 1 t Hm) as Hm'.
    destruct (ubsan_halts.Z.DeflateBlk.flush_block s 1) as [s' [b|]]; destruct (RtDeflate14.flush_block 1 t) as [[b'|]
      t'];
      cbn [fst snd option_map] in Y1, Y2, Y3, Hm' |- *; try discriminate.
    + injection Y2 as Eb. split; [exact Eb|]. split; [exact Y1|]. split; [exact Hm' | exact Y3].
    + split; [reflexivity|]. split; [exact Y1|]. split; [exact Hm' | exact Y3].
  - rewrite Hsn. destruct (Z.eqb_spec (PngModel.Trees.ts_symnext (RtDeflate14.d_ts t)) 0) as [E0|E0]; cbn [negb].
    2:{ destruct ((ep_fb _ EP) s t po pi 0 Hd He Hlb ((m_fb_lz_g gw gm) t Hm) ltac:(lia)) as (Y1 & Y2 & Y3).
      pose proof ((mt_inv_flush_block_g gw gm) 0 t Hm) as Hm'.
      destruct (ubsan_halts.Z.DeflateBlk.flush_block s 0) as [s' [b|]]; destruct (RtDeflate14.flush_block 0 t) as [[b'|]
        t'];
        cbn [fst snd option_map] in Y1, Y2, Y3, Hm' |- *; try discriminate.
      * injection Y2 as Eb. split; [exact Eb|]. split; [exact Y1|]. split; [exact Hm' | exact Y3].
      * split; [reflexivity|]. split; [exact Y1|]. split; [exact Hm' | exact Y3]. }
    cbn [fst snd]. split; [reflexivity|]. split; [exact Hd|]. split; [exact Hm|]. intros _.
    apply em_inv_of_sym0_g; [exact He|]. rewrite Hsn. exact E0.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_tail_core : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_core s ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s flush)) = fst (rt_tail_core flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s flush)) (snd (rt_tail_core flush t)) po pi
  /\ mt_inv (snd (rt_tail_core flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s flush))).
Proof.
  intros s t po pi flush Hd Hm Hc.
  destruct (m_tail_core_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
              (em_core_w_of s Hc)) as (A & B & C & D).
  set (t' := snd (rt_tail_core flush t)) in *.
  (* mt_inv back: rt_tail_core keeps d_cfg (flush_block does: RtDeflate14Facts.cf_fb), and the wrap is the geometry's *)
  assert (Cf : RtDeflate14.d_cfg t' = RtDeflate14.d_cfg t).
  { unfold t', rt_tail_core.
    destruct (Z.eqb flush Base.Z_FINISH).
    - destruct (RtDeflate14.flush_block 1 t) as [[bs|] s3] eqn:E; exact (RtDeflate14Facts.cf_fb _ _ _ _ E).
    - destruct (negb (Z.eqb (PngModel.Trees.ts_symnext (RtDeflate14.d_ts t)) 0)); [|reflexivity].
      destruct (RtDeflate14.flush_block 0 t) as [[bs|] s3] eqn:E; exact (RtDeflate14Facts.cf_fb _ _ _ _ E). }
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu, Cf, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(** S5's [set_insert] against RT's [setL_insert]. *)
(** S5's [set_insert] against RT's [setL_insert]. *)
Lemma m_tail_insert_g : forall gw gm s t po pi v5 v,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s -> v5 = v -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls
    t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_insert s v5) (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls
    t)) t) po pi
  /\ mt_inv_g gw gm (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t) /\ em_inv_w
    (ubsan_halts.Z.DeflateState.set_insert s v5).
Proof.
  intros gw gm s t po pi v5 v Hd Hm He Hv Hr.
  pose proof Hd as (_ & Hl0 & _).
  assert (Hl : lz_rel s (RtDeflate14.setD_ls (RtDeflate14.d_ls t) t)) by (rewrite rt_setD_ls_eta; exact Hl0).
  split; [|split].
  - apply (m_lz_step s _ t _ po pi Hd); [reflexivity|]. exact (lz_set_insert s t (RtDeflate14.d_ls t) v5 v Hl Hv).
  - exact ((mt_inv_set_insert_g gw gm) t v Hm Hr).
  - exact (em_inv_w_frame s (ubsan_halts.Z.DeflateState.set_insert s v5) (MFill2.m_em_of_nonlz s
    (ubsan_halts.Z.DeflateState.set_insert s v5) eq_refl) He).
Qed.
(* Corollary of the general lemma above. *)
Lemma m_tail_insert : forall s t po pi v5 v,
  dst_rel s t po pi -> mt_inv t -> em_inv s -> v5 = v -> 0 <= v <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  dst_rel (ubsan_halts.Z.DeflateState.set_insert s v5) (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls
    t)) t) po pi
  /\ mt_inv (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t) /\ em_inv
    (ubsan_halts.Z.DeflateState.set_insert s v5).
Proof.
  intros s t po pi v5 v Hd Hm He Ev Hv.
  destruct (m_tail_insert_g 15 8 s t po pi v5 v Hd (mt_inv_to_g t Hm) (em_inv_w_of s He) Ev Hv) as (A & B & C).
  (* mt_inv back: the new state differs from t only in d_ls, so the geometry and the wrap are t's *)
  assert (Mt : mt_inv (RtDeflate14.setD_ls (RtDeflate14.setL_insert v (RtDeflate14.d_ls t)) t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|]. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  apply em_inv_of_w; [|exact C].
  change (ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.set_insert s v5)) with
    (ubsan_halts.Z.DeflateState.ds_lit_bufsize s).
  exact (proj1 (ec_lbs _ (proj1 He))).
Qed.

Theorem m_fast_tail_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let s2 := ubsan_halts.Z.DeflateState.set_insert s (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s)
    (ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                             then ubsan_halts.Z.DeflateState.ds_strstart s else ubsan_halts.Z.DeflateState.MIN_MATCH -
                               1) in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush false true t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush false true t)) po pi
  /\ mt_inv_g gw gm (snd (RtDeflate14.ds_tail flush false true t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He s2. subst s2. rewrite rt_tail_fast_shape.
  pose proof Hd as (_ & Hl & _).
  pose proof (RiskIface.mi_str _ ((mtg_ms _ _) t Hm)) as Hst.
  assert (Hr : 0 <= (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (Chunk.MIN_MATCH - 1)
                     then RtDeflate14.ls_strstart (RtDeflate14.d_ls t) else Chunk.MIN_MATCH - 1)
               <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)).
  { unfold Chunk.MIN_MATCH. destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (3 - 1)); lia. }
  assert (Hv : (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s) (ubsan_halts.Z.DeflateState.MIN_MATCH - 1) then
    ubsan_halts.Z.DeflateState.ds_strstart s else ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
               = (if Z.ltb (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)) (Chunk.MIN_MATCH - 1)
                  then RtDeflate14.ls_strstart (RtDeflate14.d_ls t) else Chunk.MIN_MATCH - 1))
    by (rewrite (lzr_ss _ _ Hl); reflexivity).
  destruct ((m_tail_insert_g gw gm) s t po pi _ _ Hd Hm He Hv Hr) as (J1 & J2 & J3).
  exact ((m_tail_core_g gw gm EP) _ _ po pi flush J1 J2 (em_inv_w_core _ J3)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_fast_tail : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let s2 := ubsan_halts.Z.DeflateState.set_insert s (if Z.ltb (ubsan_halts.Z.DeflateState.ds_strstart s)
    (ubsan_halts.Z.DeflateState.MIN_MATCH - 1)
                             then ubsan_halts.Z.DeflateState.ds_strstart s else ubsan_halts.Z.DeflateState.MIN_MATCH -
                               1) in
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) = fst (RtDeflate14.ds_tail flush false true t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush)) (snd (RtDeflate14.ds_tail flush false true t)) po pi
  /\ mt_inv (snd (RtDeflate14.ds_tail flush false true t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_tail s2 flush))).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_fast_tail_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  cbv zeta in G |- *.
  destruct G as (A & B & C & D).
  set (t' := snd (RtDeflate14.ds_tail flush false true t)) in *.
  (* mt_inv back: ds_tail keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_ds_tail, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  D14: deflate_fast                                                     *)
(* ------------------------------------------------------------------------- *)

Theorem m_deflate_fast_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) = fst (RtDeflate14.deflate_fast flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) (snd (RtDeflate14.deflate_fast flush t)) pre_out
    pre_in
  /\ mt_inv_g gw gm (snd (RtDeflate14.deflate_fast flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv_w (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He Hlev.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (ubsan_halts.Z.DeflateBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold ubsan_halts.Z.DeflateBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RtDeflate14.ds_fuel t)) by (unfold RtDeflate14.ds_fuel, msr; lia).
  pose proof ((m_fast_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hlev Hn Hf) as HL.
  unfold ubsan_halts.Z.DeflateBlk.deflate_fast, RtDeflate14.deflate_fast.
  destruct (ubsan_halts.Z.DeflateBlk.deflate_fast_loop (ubsan_halts.Z.DeflateBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RtDeflate14.df_loop (RtDeflate14.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try
      contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact ((m_fast_tail_g gw gm EP) s1 t1 po pi flush H1 H2 H3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_fast : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  1 <= Chunk.dg_level (RtDeflate14.d_cfg t) <= 3 ->
  bs_of (snd (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) = fst (RtDeflate14.deflate_fast flush t)
  /\ dst_rel (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush)) (snd (RtDeflate14.deflate_fast flush t)) pre_out
    pre_in
  /\ mt_inv (snd (RtDeflate14.deflate_fast flush t))
  /\ (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm (fst
    (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))) <> 0 ->
      em_inv (fst (ubsan_halts.Z.DeflateBlk.deflate_fast s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He Hlev.
  destruct (m_deflate_fast_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He) Hlev) as (A & B & C & D).
  set (t' := snd (RtDeflate14.deflate_fast flush t)) in *.
  (* mt_inv back: deflate_fast keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : Chunk.dg_wrap (RtDeflate14.d_cfg t') = RtDeflate14.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    assert (Wt : Chunk.dg_wrap (RtDeflate14.d_cfg t) = RtDeflate14.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, Chunk.defl_geom_wrap; cbn [Chunk.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_fast, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.
