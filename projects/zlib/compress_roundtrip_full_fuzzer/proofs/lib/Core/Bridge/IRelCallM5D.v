(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallM5D — J2-M5: the block driver at the marker flushes, levels 1-9 (            ,           ; WIP)

    [br_blocks_mk]: [IRelCallD.br_blocks_g] at Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH / Z_BLOCK.  The dispatch
    returns need_more (Z_OK) or block_done; after block_done the queue is empty (IRelCallM5R: room, or nothing
    written since an empty queue), so the marker pairs of IRelCallM5P apply, then the flush and Z_OK.
    Z_FULL_FLUSH with no lookahead left (the strstart reset, statement issue (6)): option A's chain form holds with
    the empty slot set once head is cleared; the reset needs [matchavail = 0], which deflate_slow's tail gives and
    [rt_ma0] gives off deflate_slow (                      items 1-2).  r1 (                 ): [br_blocks_mk] is
    stated over a state predicate [bsI] whose dispatch returns at block_done have [matchavail = 0]
    ([bs_disp_ma], section [MaDisp]).  The intended instance is             's [RtParamsBs.bs_inv] with the
    second half of [RtDeflate14Facts.bs_dispatch] (written; its build timed out at 1800 s in             's rbs2, so
    the instance lives apart, in IRelCallM5B, until it builds). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateBlk ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallCF Core.Bridge.IRelCallCS
  Core.Bridge.IRelCallE Core.Bridge.IRelCallH Core.Bridge.IRelCallF Core.Bridge.IRelCallB Core.Bridge.IRelCallD
  Core.Bridge.IRelCallM5R Core.Bridge.IRelCallM5P.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDispatch Core.Bridge.DEmit.BrTopDefs Core.Bridge.DEmit.BrDFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZHeader.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchIface Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  CLEAR_HASH (Z_FULL_FLUSH, lookahead left)                             *)
(* ------------------------------------------------------------------------- *)

Lemma pair_clear_hash_g : forall w m s t po pi, dst_rel s t po pi -> mt_inv_g w m t ->
  dst_rel (ubsan_halts.Z.DeflateLz.clear_hash s) (RtDeflate14.setD_ls (RtDeflate14.clear_hash (RtDeflate14.d_cfg t)
    (RtDeflate14.d_ls t)) t) po pi.
Proof.
  intros w m s t po pi Hrel Hmt.
  pose proof Hrel as (Hg & Hlz & _).
  destruct ((m_clear_hash_g w m) s t Hlz ((m_s5_geom_g w m) s t Hg Hmt) ((m_cfg_facts_g w m) t Hmt)) as (Hl & Hv).
  exact (m_lz_step s (ubsan_halts.Z.DeflateLz.clear_hash s) t _ po pi Hrel Hv Hl).
Qed.
Lemma pair_clear_hash : forall s t po pi, dst_rel s t po pi -> mt_inv t ->
  dst_rel (ubsan_halts.Z.DeflateLz.clear_hash s) (RtDeflate14.setD_ls (RtDeflate14.clear_hash (RtDeflate14.d_cfg t)
    (RtDeflate14.d_ls t)) t) po pi.
Proof. intros s t po pi H M. exact ((pair_clear_hash_g 15 8) s t po pi H (mt_inv_to_g t M)). Qed.

Lemma mt_inv_clear_hash_g : forall w m t, mt_inv_g w m t -> mt_inv_g w m (RtDeflate14.setD_ls (RtDeflate14.clear_hash
  (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t)) t).
Proof.
  intros w m t H. destruct H as [Geo Lv Cfg Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Strat].
  constructor; try assumption.
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm]. constructor; try assumption.
  change (MsDefs.ms_chain_ok (RtDeflate14.d_cfg t) (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))).
  unfold MsDefs.ms_chain_ok in *. destruct Ch as [Ch1 Ch2]. split.
  - intros i Hi. unfold RtDeflate14.clear_hash. cbn [RtDeflate14.ls_head RtDeflate14.ls_strstart RtDeflate14.setL_head].
    replace ((0 <=? i) && (i <? Chunk.dg_hash_size (RtDeflate14.d_cfg t))) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    unfold RtDeflate14.NIL. split; [lia | left; reflexivity].
  - (* option A (env81): the prev half is a reachable-slot set; clear_hash empties every head, the set stays *)
    destruct Ch2 as (WS & H1 & H2). exists WS. split; [|exact H2].
    intros i Hi. left. unfold RtDeflate14.clear_hash. cbn [RtDeflate14.ls_head RtDeflate14.setL_head].
    replace ((0 <=? i) && (i <? Chunk.dg_hash_size (RtDeflate14.d_cfg t))) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_clear_hash : forall t, mt_inv t -> mt_inv (RtDeflate14.setD_ls (RtDeflate14.clear_hash (RtDeflate14.d_cfg
  t) (RtDeflate14.d_ls t)) t).
Proof.
  intros t H. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_inv_clear_hash_g 15 8 t (mt_inv_to_g t H)) | exact (mt_wrap _ H)].
Qed.

Lemma em_core_b_clear_hash_g : forall s, em_core_b_w s -> em_core_b_w (ubsan_halts.Z.DeflateLz.clear_hash s).
Proof.
  intros s [Hc Hq]. constructor.
  - refine (em_inv_w_frame _ _ _ Hc). unfold em_view, ubsan_halts.Z.DeflateLz.clear_hash. cbv zeta.
    autorewrite with s5f_head s5f_pending s5f_pending_out. reflexivity.
  - unfold ubsan_halts.Z.DeflateLz.clear_hash. cbv zeta. autorewrite with s5f_head. exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_clear_hash : forall s, em_core_b s -> em_core_b (ubsan_halts.Z.DeflateLz.clear_hash s).
Proof.
  intros s B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_clear_hash_g s (em_core_b_to_w s B)).
Qed.

Lemma s5_clear_hash_la : forall s, ubsan_halts.Z.DeflateState.ds_lookahead (ubsan_halts.Z.DeflateLz.clear_hash s) =
  ubsan_halts.Z.DeflateState.ds_lookahead s.
Proof. intros s. unfold ubsan_halts.Z.DeflateLz.clear_hash. cbv zeta. autorewrite with s5f_head. reflexivity. Qed.

Lemma dst_rel_la : forall s t po pi, dst_rel s t po pi -> ubsan_halts.Z.DeflateState.ds_lookahead s =
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t).
Proof.
  intros s t po pi Hrel. pose proof Hrel as (_ & Hz & _). unfold lz_rel in Hz. cbv zeta in Hz.
  destruct Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L & _). exact L.
Qed.

(* ------------------------------------------------------------------------- *)
(* 1b. The reset after CLEAR_HASH (Z_FULL_FLUSH, no lookahead left)          *)
(* ------------------------------------------------------------------------- *)

(** RT's reset of the LZ state (deflate.c: [s->strstart = 0; s->block_start = 0L; s->insert = 0;]). *)
Definition rt_reset (l : RtDeflate14.LSt) : RtDeflate14.LSt := RtDeflate14.setL_insert 0 (RtDeflate14.setL_blockstart 0
  (RtDeflate14.setL_strstart 0 l)).

(** S5's. *)
Definition s5_reset (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_insert (ubsan_halts.Z.DeflateState.set_block_start
    (ubsan_halts.Z.DeflateState.set_strstart s 0) 0) 0.

Lemma pair_reset : forall s t po pi, dst_rel s t po pi ->
  dst_rel (s5_reset s) (RtDeflate14.setD_ls (rt_reset (RtDeflate14.d_ls t)) t) po pi.
Proof.
  intros s t po pi Hrel.
  apply (m_lz_step s (s5_reset s) t _ po pi Hrel).
  - unfold nonlz_view, s5_reset. autorewrite with s5f_insert s5f_block_start s5f_strstart. reflexivity.
  - pose proof Hrel as (_ & Hl & _). unfold lz_rel in *. cbv zeta in *. unfold s5_reset, rt_reset.
    autorewrite with s5f_insert s5f_block_start s5f_strstart.
    cbn [RtDeflate14.d_ls RtDeflate14.setD_ls RtDeflate14.setL_insert RtDeflate14.setL_blockstart
      RtDeflate14.setL_strstart RtDeflate14.ls_window RtDeflate14.ls_prev RtDeflate14.ls_head
         RtDeflate14.ls_insh RtDeflate14.ls_blockstart RtDeflate14.ls_matchlen RtDeflate14.ls_prevmatch
           RtDeflate14.ls_matchavail RtDeflate14.ls_strstart
         RtDeflate14.ls_matchstart RtDeflate14.ls_lookahead RtDeflate14.ls_prevlen RtDeflate14.ls_insert
           RtDeflate14.ls_highwater RtDeflate14.ls_windowsize].
    destruct Hl as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17
                    & L18).
    exact (conj L1 (conj L2 (conj L3 (conj L4 (conj L5 (conj L6 (conj L7 (conj L8 (conj eq_refl (conj L10
            (conj L11 (conj L12 (conj eq_refl (conj L14 (conj L15 (conj L16 (conj eq_refl L18))))))))))))))))).
Qed.

Lemma pair_full_reset_g : forall w m s t po pi, dst_rel s t po pi -> mt_inv_g w m t ->
  dst_rel (s5_reset (ubsan_halts.Z.DeflateLz.clear_hash s)) (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash
    (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t) po pi.
Proof.
  intros w m s t po pi Hrel Hmt.
  exact (pair_reset _ _ po pi ((pair_clear_hash_g w m) s t po pi Hrel Hmt)).
Qed.
Lemma pair_full_reset : forall s t po pi, dst_rel s t po pi -> mt_inv t ->
  dst_rel (s5_reset (ubsan_halts.Z.DeflateLz.clear_hash s)) (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash
    (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t) po pi.
Proof. intros s t po pi H M. exact ((pair_full_reset_g 15 8) s t po pi H (mt_inv_to_g t M)). Qed.

Ltac rs_red :=
  cbn [rt_reset RtDeflate14.d_ls RtDeflate14.d_cfg RtDeflate14.d_strm RtDeflate14.d_wrap RtDeflate14.setD_ls
    RtDeflate14.setL_insert RtDeflate14.setL_blockstart RtDeflate14.setL_strstart
       RtDeflate14.clear_hash RtDeflate14.setL_head RtDeflate14.ls_strstart RtDeflate14.ls_blockstart
         RtDeflate14.ls_insert RtDeflate14.ls_lookahead RtDeflate14.ls_matchlen
       RtDeflate14.ls_matchstart RtDeflate14.ls_matchavail RtDeflate14.ls_windowsize RtDeflate14.ls_prevlen
         RtDeflate14.ls_highwater RtDeflate14.ls_window RtDeflate14.ls_head
       RtDeflate14.ls_prev].

(** RT's side: [mt_inv] after the reset.  Head is all NIL after CLEAR_HASH, so option A's chain form holds with the
    empty slot set (the stale [prev] entries are unreachable); with no lookahead the pending-match fields are
    below MIN_MATCH ([ms_fast_inv] / [ms_slow_inv]); [matchavail = 0] is the premise. *)
(** RT's side: [mt_inv_g w m] after the reset.  Head is all NIL after CLEAR_HASH, so option A's chain form holds with the
    empty slot set (the stale [prev] entries are unreachable); with no lookahead the pending-match fields are
    below MIN_MATCH ([ms_fast_inv] / [ms_slow_inv]); [matchavail = 0] is the premise. *)
Lemma mt_inv_full_reset_g : forall w m t, mt_inv_g w m t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  mt_inv_g w m (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t).
Proof.
  intros w m t H Hla Hma.
  destruct H as [Geo Lv Cfg Wr Rb Ms Fa Sl Win Ma Ml Bs Hw Slid Inl Pend Strat].
  unfold RiskIface.ms_fast_inv, RiskIface.ms_slow_inv in Fa, Sl.
  assert (Hml3 : RtDeflate14.ls_matchlen (RtDeflate14.d_ls t) < Chunk.MIN_MATCH).
  { destruct (Z_le_gt_dec (Chunk.dg_level (RtDeflate14.d_cfg t)) 3) as [L|L].
    - exact (proj1 (Fa L)).
    - destruct (proj1 (Sl ltac:(lia))) as [M|M]; [exact M | unfold Chunk.MIN_MATCH; lia]. }
  destruct Ms as [Ch Ws Md Wz Str Lk Rm Ins Wm Hm Wp].
  destruct Slid as (slid & Hs0 & Hdone & _).
  assert (Hdn : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  constructor.
  - exact Geo.
  - exact Lv.
  - exact Cfg.
  - exact Wr.
  - exact Rb.
  - constructor.
    + change (MsDefs.ms_chain_ok (RtDeflate14.d_cfg t) (rt_reset (RtDeflate14.clear_hash (RtDeflate14.d_cfg t)
      (RtDeflate14.d_ls t)))).
      unfold MsDefs.ms_chain_ok, rt_reset, RtDeflate14.clear_hash. split.
      * intros i Hi.
        cbn [RtDeflate14.ls_head RtDeflate14.ls_strstart RtDeflate14.setL_head RtDeflate14.setL_insert
          RtDeflate14.setL_blockstart RtDeflate14.setL_strstart].
        replace ((0 <=? i) && (i <? Chunk.dg_hash_size (RtDeflate14.d_cfg t))) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        unfold RtDeflate14.NIL. split; [lia | left; reflexivity].
      * exists (fun _ => False). split.
        -- intros i Hi. left.
           cbn [RtDeflate14.ls_head RtDeflate14.setL_head RtDeflate14.setL_insert RtDeflate14.setL_blockstart
             RtDeflate14.setL_strstart].
           replace ((0 <=? i) && (i <? Chunk.dg_hash_size (RtDeflate14.d_cfg t))) with true
             by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
           reflexivity.
        -- intros q F. destruct F.
    + exact Ws.
    + exact Md.
    + exact Wz.
    + rs_red. lia.
    + exact Lk.
    + rs_red. lia.
    + rs_red. lia.
    + exact Wm.
    + exact Hm.
    + exact Wp.
  - exact Fa.
  - unfold RiskIface.ms_slow_inv. rs_red. intros L. split; [left; exact Hml3 | intros M; lia].
  - exact Win.
  - left. exact Hma.
  - exact Ml.
  - rs_red. lia.
  - exact Hw.
  - exists (Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))). rs_red. rewrite Hla.
    split; [exact Hdn|]. split; [lia|]. split; [lia|]. split; intros M; lia.
  - (* B4: the reset empties the block (strstart = block_start = 0); the symbols and the call's input stay *)
    split; [| exact (proj2 Inl)].
    apply (blk_ok_step t); [exact (proj1 (proj1 Inl)) | cbn [RtDeflate14.d_ts RtDeflate14.d_ls RtDeflate14.setD_ls];
      rs_red; lia
                           | exact (proj1 Inl)].
  - rs_red. intros M. lia.
  - exact Strat.
Qed.
(* Corollary of the general lemma above. *)
Lemma mt_inv_full_reset : forall t, mt_inv t ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 ->
  mt_inv (RtDeflate14.setD_ls (rt_reset (RtDeflate14.clear_hash (RtDeflate14.d_cfg t) (RtDeflate14.d_ls t))) t).
Proof.
  intros t H L M. apply (proj2 (mt_inv_g_15_8 _)).
  split; [exact (mt_inv_full_reset_g 15 8 t (mt_inv_to_g t H) L M) | exact (mt_wrap _ H)].
Qed.

(** S5's side: the emitter invariant does not read strstart / block_start / insert. *)
(** S5's side: the emitter invariant does not read strstart / block_start / insert. *)
Lemma em_core_b_reset_g : forall s, em_core_b_w s -> em_core_b_w (s5_reset s).
Proof.
  intros s [Hc Hq]. constructor.
  - refine (em_inv_w_frame _ _ _ Hc). unfold em_view, s5_reset.
    autorewrite with s5f_pending s5f_pending_out s5f_insert s5f_block_start s5f_strstart. reflexivity.
  - unfold s5_reset. autorewrite with s5f_insert s5f_block_start s5f_strstart. exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_reset : forall s, em_core_b s -> em_core_b (s5_reset s).
Proof.
  intros s B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_reset_g s (em_core_b_to_w s B)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The driver                                                            *)
(* ------------------------------------------------------------------------- *)

(** The tests of a numeral flush against the flush constants.  Each test is rewritten by an equation whose proof is
    [eq_refl]: the proof term then names the test and its value, so the kernel checks each test by itself. *)
Ltac eval_flush_tests :=
  repeat match goal with
  | |- context [Z.eqb ?n ?c] =>
      lazymatch n with Zpos _ => idtac | Z0 => idtac end;
      lazymatch c with
      | Z_PARTIAL_FLUSH => idtac | Z_BLOCK => idtac | Z_FULL_FLUSH => idtac | Z_FINISH => idtac
      | Z_NO_FLUSH => idtac
      | RtDeflate14.Z_PARTIAL_FLUSH => idtac | Base.Z_BLOCK => idtac | RtDeflate14.Z_FULL_FLUSH => idtac
      | Base.Z_FINISH => idtac | Base.Z_NO_FLUSH => idtac
      end;
      let v := eval vm_compute in (Z.eqb n c) in rewrite (eq_refl v : Z.eqb n c = v)
  end.

(** After the marker: the flush, then Z_OK (with last_flush -1 when the room is full). *)
(** After the marker: the flush, then Z_OK (with last_flush -1 when the room is full). *)
Ltac finish_marker_g w m Hrelm Hmtm Hbm :=
  lazymatch type of Hrelm with dst_rel ?sm ?tm ?po ?pi =>
    destruct (em_core_b_facts_g sm Hbm) as (mF1 & mF2 & mF3 & mF4 & mF5 & mF6 & mF7);
    pose proof (dst_flush_pending_b sm tm po pi Hrelm mF1 mF2 mF3 mF4 mF5 mF6 mF7) as mRel3;
    pose proof (em_core_b_fp_g sm Hbm) as mB3;
    destruct (rt_flush_pending_frame tm) as (mR1 & mR2 & mR3 & mR4 & mR5 & mR6 & mR7 & mR8 & _);
    pose proof ((mt_inv_g_frame w m) tm (RtDeflate14.flush_pending tm) mR1 mR4 mR5 mR6 mR7 mR8 (flush_pending_symnext
      tm) Hmtm) as mMt3;
    destruct (dst_rel_avail _ _ _ _ mRel3) as [mA3 _];
    rewrite mA3;
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending sm))) 0) eqn:mEz3;
    [ eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact (dst_rel_set_last_flush _ _ po pi (-1) (-1) eq_refl mRel3)|];
      split; [left; exact ((mt_inv_set_lastflush_g w m) _ (-1) mMt3) | exact (em_core_b_set_last_flush_g _ (-1) mB3)]
    | eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact mRel3|]; split; [left; exact mMt3 | exact mB3] ]
  end.

Ltac finish_marker Hrelm Hmtm Hbm :=
  lazymatch type of Hrelm with dst_rel ?sm ?tm ?po ?pi =>
    destruct (em_core_b_facts sm Hbm) as (mF1 & mF2 & mF3 & mF4 & mF5 & mF6 & mF7);
    pose proof (dst_flush_pending_b sm tm po pi Hrelm mF1 mF2 mF3 mF4 mF5 mF6 mF7) as mRel3;
    pose proof (em_core_b_fp sm Hbm) as mB3;
    destruct (rt_flush_pending_frame tm) as (mR1 & mR2 & mR3 & mR4 & mR5 & mR6 & mR7 & mR8 & _);
    pose proof (mt_inv_frame tm (RtDeflate14.flush_pending tm) mR1 mR4 mR5 mR6 mR7 mR8 (flush_pending_symnext tm) Hmtm)
      as mMt3;
    destruct (dst_rel_avail _ _ _ _ mRel3) as [mA3 _];
    rewrite mA3;
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm
      (ubsan_halts.Z.DeflateLz.flush_pending sm))) 0) eqn:mEz3;
    [ eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact (dst_rel_set_last_flush _ _ po pi (-1) (-1) eq_refl mRel3)|];
      split; [left; exact (mt_inv_set_lastflush _ (-1) mMt3) | exact (em_core_b_set_last_flush _ (-1) mB3)]
    | eexists _, _; split; [reflexivity|]; split; [reflexivity|];
      split; [exact mRel3|]; split; [left; exact mMt3 | exact mB3] ]
  end.

Section MaDisp.

(** A state predicate under which a dispatch that answers block_done leaves no pending literal
    (                       bd_sym at the dispatch return, with rt_ma0 off deflate_slow). *)
Variable bsI : RtDeflate14.DSt -> Prop.
Hypothesis bs_disp_ma : forall flush t sa, bsI t -> RtDeflate14.dispatch flush t = (RtDeflate14.BlockDone, sa) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls sa) = 0.

Theorem br_blocks_mk_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> forall s t pre_out pre_in flush,
  mk_flush flush ->
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> bsI t -> em_inv_w s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  ubsan_halts.Z.DeflateState.ds_status s <> ubsan_halts.Z.DeflateState.FINISH_STATE ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv_g w m t' \/ fin_inv_g w m t') /\ em_core_b_w (fst (s5_tail s flush)).
Proof using bsI bs_disp_ma.
  intros w m EP s t pre_out pre_in flush Hf Hrel Hmt Hbsi Hem Hl1 Hst.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
  pose proof Hem as [Hc0 _]. pose proof (ecw_pending _ Hc0) as P0.
  assert (Hf0 : flush <> 0) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  replace (negb (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) || negb
    (ubsan_halts.Z.DeflateState.ds_lookahead s =? 0)
           || negb (flush =? Z_NO_FLUSH) && negb (ubsan_halts.Z.DeflateState.ds_status s =?
             ubsan_halts.Z.DeflateState.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff;
        split; apply negb_true_iff, Z.eqb_neq; [exact Hf0 | exact Hst]).
  replace (negb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) =? 0) || negb (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) =? 0)
           || negb (flush =? Base.Z_NO_FLUSH) && negb (RtDeflate14.d_status t =? RtDeflate14.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff;
        split; apply negb_true_iff, Z.eqb_neq; [exact Hf0 | rewrite <- Hstat; exact Hst]).
  cbv beta iota.
  pose proof ((br_dispatch_g_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
  pose proof ((br_dispatch_g_b_g w m EP) s t pre_out pre_in flush Hrel Hmt Hem Hl1) as Hb1.
  destruct (ubsan_halts.Z.Deflate.run_compress_func s flush) as [s1 bst] eqn:Er.
  destruct (RtDeflate14.dispatch flush t) as [bs sa] eqn:Ed.
  cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1.
  destruct ((rt_dispatch_mk_g w m) t flush bs sa Hmt Hl1 Hf Ed) as (Hbk & Hbd).
  destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
  destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in Hbk, Hbd |- *.
  - (* need_more: Z_OK *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    rewrite Ha1.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact ((mt_inv_set_lastflush_g w m) sa (-1) Hmt1)| exact (em_core_b_set_last_flush_g s1 (-1) Hb1)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
  - (* block_done: the marker, the flush, Z_OK *)
    destruct (Hbd eq_refl) as (Hsn_rt & Hrb).
    assert (Hma1 : RtDeflate14.ls_matchavail (RtDeflate14.d_ls sa) = 0)
      by (apply (bs_disp_ma flush t sa Hbsi); rewrite Ed, Hbs; reflexivity).
    assert (He1 : em_inv_w s1).
    { destruct Hrb as [Hr|Hr].
      - apply Hem1. rewrite <- Ha1. exact Hr.
      - apply (em_inv_of_b_drained_g _ Hb1).
        rewrite <- (DZHeader.pend_zlen _ _ _ _ Hrel1). rewrite Hr. rewrite (DZHeader.pend_zlen _ _ _ _ Hrel).
        exact P0. }
    assert (Hsn1 : ubsan_halts.Z.DeflateState.ds_sym_next s1 = 0) by (rewrite (dst_rel_symnext _ _ _ _ Hrel1); exact
      Hsn_rt).
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    destruct Hf as [-> | [-> | [-> | ->]]]; eval_flush_tests; cbv beta iota delta [negb].
    + (* Z_PARTIAL_FLUSH: _tr_align *)
      pose proof (pair_tr_align_g s1 sa pre_out pre_in Hrel1 He1) as Hrelm.
      assert (Hmtm : mt_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts sa)) sa))
        by (apply ((mt_inv_g_frame w m) sa); first [reflexivity | exact Hmt1]).
      pose proof (em_core_b_tr_align_g s1 He1) as Hbm.
      finish_marker_g w m Hrelm Hmtm Hbm.
    + (* Z_SYNC_FLUSH: the empty stored block *)
      destruct (pair_tsb0_g s1 sa pre_out pre_in Hrel1 He1 Hsn1) as (Hrelm & Hbm).
      assert (Hmtm : mt_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa))
        sa))
        by (apply ((mt_inv_g_frame w m) sa); first [reflexivity | exact Hmt1]).
      finish_marker_g w m Hrelm Hmtm Hbm.
    + (* Z_FULL_FLUSH: the empty stored block, CLEAR_HASH, and the reset when no lookahead is left *)
      destruct (pair_tsb0_g s1 sa pre_out pre_in Hrel1 He1 Hsn1) as (Hrel2 & Hb2).
      assert (Hmt2 : mt_inv_g w m (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa))
        sa))
        by (apply ((mt_inv_g_frame w m) sa); first [reflexivity | exact Hmt1]).
      set (X := ubsan_halts.Z.Trees.tr_stored_block s1 None 0 0) in *.
      set (Y := RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa)) sa) in *.
      assert (Ela : ubsan_halts.Z.DeflateState.ds_lookahead (ubsan_halts.Z.DeflateLz.clear_hash X) =
        RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y))).
      { rewrite s5_clear_hash_la. exact (dst_rel_la _ _ _ _ Hrel2). }
      rewrite Ela.
      destruct (Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y))) 0)
        eqn:Ela0.
      * (* the strstart reset (statement issue (6)): option A's chain form, matchavail 0 from bs_dispatch *)
        assert (HlaY : RtDeflate14.ls_lookahead (RtDeflate14.d_ls Y) = 0) by (apply Z.eqb_eq in Ela0; exact Ela0).
        pose proof ((pair_full_reset_g w m) X Y pre_out pre_in Hrel2 Hmt2) as Hrelm.
        pose proof ((mt_inv_full_reset_g w m) Y Hmt2 HlaY Hma1) as Hmtm.
        pose proof (em_core_b_reset_g _ (em_core_b_clear_hash_g X Hb2)) as Hbm.
        unfold s5_reset, rt_reset in Hrelm, Hmtm, Hbm.
        finish_marker_g w m Hrelm Hmtm Hbm.
      * pose proof ((pair_clear_hash_g w m) X Y pre_out pre_in Hrel2 Hmt2) as Hrelm.
        pose proof ((mt_inv_clear_hash_g w m) Y Hmt2) as Hmtm.
        pose proof (em_core_b_clear_hash_g X Hb2) as Hbm.
        finish_marker_g w m Hrelm Hmtm Hbm.
    + (* Z_BLOCK: no marker *)
      pose proof (em_core_b_of_g s1 He1) as Hbm.
      finish_marker_g w m Hrel1 Hmt1 Hbm.
  - (* finish_started: not at a marker flush *)
    exfalso. destruct Hbk as [F|F]; discriminate F.
  - (* finish_done: not at a marker flush *)
    exfalso. destruct Hbk as [F|F]; discriminate F.
Qed.
(* Proved directly: it sits in a section, where a corollary may close over other section hypotheses than the old proof. *)
Theorem br_blocks_mk : forall s t pre_out pre_in flush,
  mk_flush flush ->
  dst_rel s t pre_out pre_in -> mt_inv t -> bsI t -> em_inv s -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg t) ->
  ubsan_halts.Z.DeflateState.ds_status s <> ubsan_halts.Z.DeflateState.FINISH_STATE ->
  exists code t', RtDeflate14.deflate_run flush t = RtDeflate14.DfRet code t'
    /\ snd (s5_tail s flush) = code
    /\ dst_rel (fst (s5_tail s flush)) t' pre_out pre_in
    /\ (mt_inv t' \/ fin_inv t') /\ em_core_b (fst (s5_tail s flush)).
Proof using bsI bs_disp_ma.
  intros s t pre_out pre_in flush Hf Hrel Hmt Hbsi Hem Hl1 Hst.
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Hstat & _ & _).
  pose proof Hem as [Hc0 _]. pose proof (ec_pending _ Hc0) as P0.
  assert (Hf0 : flush <> 0) by (destruct Hf as [->|[->|[->| ->]]]; discriminate).
  unfold s5_tail, ubsan_halts.Z.Deflate.deflate_blocks, RtDeflate14.deflate_run.
  replace (negb (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm s) =? 0) || negb
    (ubsan_halts.Z.DeflateState.ds_lookahead s =? 0)
           || negb (flush =? Z_NO_FLUSH) && negb (ubsan_halts.Z.DeflateState.ds_status s =?
             ubsan_halts.Z.DeflateState.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff;
        split; apply negb_true_iff, Z.eqb_neq; [exact Hf0 | exact Hst]).
  replace (negb (Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) =? 0) || negb (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) =? 0)
           || negb (flush =? Base.Z_NO_FLUSH) && negb (RtDeflate14.d_status t =? RtDeflate14.FINISH_STATE)) with true
    by (symmetry; apply orb_true_iff; right; apply andb_true_iff;
        split; apply negb_true_iff, Z.eqb_neq; [exact Hf0 | rewrite <- Hstat; exact Hst]).
  cbv beta iota.
  pose proof (br_dispatch_g s t pre_out pre_in flush Hrel Hmt Hem Hl1) as (Hbs & Hrel1 & Hmt1 & Hem1).
  pose proof (br_dispatch_g_b s t pre_out pre_in flush Hrel Hmt Hem Hl1) as Hb1.
  destruct (ubsan_halts.Z.Deflate.run_compress_func s flush) as [s1 bst] eqn:Er.
  destruct (RtDeflate14.dispatch flush t) as [bs sa] eqn:Ed.
  cbn [fst snd] in Hbs, Hrel1, Hmt1, Hem1, Hb1.
  destruct (rt_dispatch_mk t flush bs sa Hmt Hl1 Hf Ed) as (Hbk & Hbd).
  destruct (dst_rel_avail _ _ _ _ Hrel1) as [Ha1 _].
  destruct bst; cbn [bs_of] in Hbs; rewrite <- Hbs in Hbk, Hbd |- *.
  - (* need_more: Z_OK *)
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    rewrite Ha1.
    destruct (Z.eqb (ubsan_halts.Z.DeflateState.cs_avail_out (ubsan_halts.Z.DeflateState.ds_strm s1)) 0) eqn:Ez.
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact (dst_rel_set_last_flush s1 sa pre_out pre_in (-1) (-1) eq_refl Hrel1)|].
      split; [left; exact (mt_inv_set_lastflush sa (-1) Hmt1)| exact (em_core_b_set_last_flush s1 (-1) Hb1)].
    + eexists _, _. split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|].
      split; [exact Hrel1|]. split; [left; exact Hmt1| exact Hb1].
  - (* block_done: the marker, the flush, Z_OK *)
    destruct (Hbd eq_refl) as (Hsn_rt & Hrb).
    assert (Hma1 : RtDeflate14.ls_matchavail (RtDeflate14.d_ls sa) = 0)
      by (apply (bs_disp_ma flush t sa Hbsi); rewrite Ed, Hbs; reflexivity).
    assert (He1 : em_inv s1).
    { destruct Hrb as [Hr|Hr].
      - apply Hem1. rewrite <- Ha1. exact Hr.
      - apply (em_inv_of_b_drained _ Hb1).
        rewrite <- (DZHeader.pend_zlen _ _ _ _ Hrel1). rewrite Hr. rewrite (DZHeader.pend_zlen _ _ _ _ Hrel).
        exact P0. }
    assert (Hsn1 : ubsan_halts.Z.DeflateState.ds_sym_next s1 = 0) by (rewrite (dst_rel_symnext _ _ _ _ Hrel1); exact
      Hsn_rt).
    cbv zeta. cbn [ubsan_halts.Z.DeflateLz.block_state_eqb orb andb negb]. cbv iota.
    destruct Hf as [-> | [-> | [-> | ->]]]; eval_flush_tests; cbv beta iota delta [negb].
    + (* Z_PARTIAL_FLUSH: _tr_align *)
      pose proof (pair_tr_align s1 sa pre_out pre_in Hrel1 He1) as Hrelm.
      assert (Hmtm : mt_inv (RtDeflate14.setD_ts (PngModel.Trees.tr_align (RtDeflate14.d_ts sa)) sa))
        by (apply (mt_inv_frame sa); first [reflexivity | exact Hmt1]).
      pose proof (em_core_b_tr_align s1 He1) as Hbm.
      finish_marker Hrelm Hmtm Hbm.
    + (* Z_SYNC_FLUSH: the empty stored block *)
      destruct (pair_tsb0 s1 sa pre_out pre_in Hrel1 He1 Hsn1) as (Hrelm & Hbm).
      assert (Hmtm : mt_inv (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa)) sa))
        by (apply (mt_inv_frame sa); first [reflexivity | exact Hmt1]).
      finish_marker Hrelm Hmtm Hbm.
    + (* Z_FULL_FLUSH: the empty stored block, CLEAR_HASH, and the reset when no lookahead is left *)
      destruct (pair_tsb0 s1 sa pre_out pre_in Hrel1 He1 Hsn1) as (Hrel2 & Hb2).
      assert (Hmt2 : mt_inv (RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa)) sa))
        by (apply (mt_inv_frame sa); first [reflexivity | exact Hmt1]).
      set (X := ubsan_halts.Z.Trees.tr_stored_block s1 None 0 0) in *.
      set (Y := RtDeflate14.setD_ts (PngModel.Trees.tr_stored_block [] 0 0 (RtDeflate14.d_ts sa)) sa) in *.
      assert (Ela : ubsan_halts.Z.DeflateState.ds_lookahead (ubsan_halts.Z.DeflateLz.clear_hash X) =
        RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y))).
      { rewrite s5_clear_hash_la. exact (dst_rel_la _ _ _ _ Hrel2). }
      rewrite Ela.
      destruct (Z.eqb (RtDeflate14.ls_lookahead (RtDeflate14.clear_hash (RtDeflate14.d_cfg Y) (RtDeflate14.d_ls Y))) 0)
        eqn:Ela0.
      * (* the strstart reset (statement issue (6)): option A's chain form, matchavail 0 from bs_dispatch *)
        assert (HlaY : RtDeflate14.ls_lookahead (RtDeflate14.d_ls Y) = 0) by (apply Z.eqb_eq in Ela0; exact Ela0).
        pose proof (pair_full_reset X Y pre_out pre_in Hrel2 Hmt2) as Hrelm.
        pose proof (mt_inv_full_reset Y Hmt2 HlaY Hma1) as Hmtm.
        pose proof (em_core_b_reset _ (em_core_b_clear_hash X Hb2)) as Hbm.
        unfold s5_reset, rt_reset in Hrelm, Hmtm, Hbm.
        finish_marker Hrelm Hmtm Hbm.
      * pose proof (pair_clear_hash X Y pre_out pre_in Hrel2 Hmt2) as Hrelm.
        pose proof (mt_inv_clear_hash Y Hmt2) as Hmtm.
        pose proof (em_core_b_clear_hash X Hb2) as Hbm.
        finish_marker Hrelm Hmtm Hbm.
    + (* Z_BLOCK: no marker *)
      pose proof (em_core_b_of s1 He1) as Hbm.
      finish_marker Hrel1 Hmt1 Hbm.
  - (* finish_started: not at a marker flush *)
    exfalso. destruct Hbk as [F|F]; discriminate F.
  - (* finish_done: not at a marker flush *)
    exfalso. destruct Hbk as [F|F]; discriminate F.
Qed.

End MaDisp.
