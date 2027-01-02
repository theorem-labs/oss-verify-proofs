(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                        with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrFbFin — pair D22 assembled: [_tr_flush_block], S5 vs RT.

    S5's flush is [tfb_fin last (tfb_emit d X6 mb buf len last)]
    ([FlushBlockModel.tr_flush_block_eq], [Z.RefDeflSafeE5.tfb_pre_ov]); RT's
    is [rt_fin last (set_bw (rt_emit_bw d ...) s2)] ([BrFbKitLB.rt_fb_split]).
    The branch [d] is the same on both sides ([branch_agree]), the trees at
    the branch point are related ([BrFbPre]), and so are the block's bits
    ([BrFbEmit]).  [fin_rel] then closes the relation over the final
    [init_block] / [bi_windup] with the emitted state abstract; the frames
    for the clusters D22 does not write come from S5's [fb_post]
    ([fp_keep], [fp_pbl]) and [tr_flush_block_strm]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.DeflateOverlay
  ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeE1 ubsan_halts.Z.RefDeflSafeE3 ubsan_halts.Z.RefDeflSafeE5
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.OverlayCoreL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrSendAllLB Core.Bridge.DEmit.BrStoredLB Core.Bridge.DEmit.BrFbKitLB
  Core.Bridge.DEmit.BrFbPreLB Core.Bridge.DEmit.BrFbEmitLB Core.Bridge.DEmit.BrTrFlushDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DTreeIfaceLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma rt_fb_split' : forall buf sl last level strategy dtype ts, 0 < level ->
  PngModel.Trees.tr_flush_block buf sl last level strategy dtype ts =
  (if Z.eqb dtype PngModel.Trees.Z_UNKNOWN then PngModel.Trees.detect_data_type (PngModel.Trees.ts_trees ts
    PngModel.Trees.TK_L) else dtype,
   rt_fin last (PngModel.Trees.set_bw (rt_emit_bw (rt_branch buf sl strategy (snd (rt_tp ts))) buf sl last
                             (fst (rt_tp ts)) (snd (rt_tp ts)))
                          (snd (rt_tp ts)))).
Proof. intros. rewrite rt_fb_split by assumption. reflexivity. Qed.

Lemma trel_set_bw : forall s ts b, trel s ts -> trel s (PngModel.Trees.set_bw b ts).
Proof. intros s ts b H. exact H. Qed.

Lemma d_ts_setD_ts : forall x t, RtDeflate14.d_ts (RtDeflate14.setD_ts x t) = x.
Proof. reflexivity. Qed.
Lemma ts_bw_set_bw : forall b ts, PngModel.Trees.ts_bw (PngModel.Trees.set_bw b ts) = b.
Proof. reflexivity. Qed.
Lemma ts_symnext_set_bw : forall b ts, PngModel.Trees.ts_symnext (PngModel.Trees.set_bw b ts) =
  PngModel.Trees.ts_symnext ts.
Proof. reflexivity. Qed.

Lemma gl_fields : forall a b, gl_view a = gl_view b ->
  ubsan_halts.Z.DeflateState.ds_lit_bufsize a = ubsan_halts.Z.DeflateState.ds_lit_bufsize b /\
    ubsan_halts.Z.DeflateState.ds_sym_end a = ubsan_halts.Z.DeflateState.ds_sym_end b.
Proof. intros a b E. unfold gl_view in E. injection E. intros. split; assumption. Qed.

(** The final [init_block] (and, for the last block, [bi_windup]) with the
    emitted state [P] and RT's emitted bit writer [B] abstract. *)
Lemma fin_rel : forall s t pre_out pre_in last (P : ubsan_halts.Z.DeflateState.deflate_state) (B : ZBitsOut.BW) (s2 :
  PngModel.Trees.TSt) dt,
  dst_rel s t pre_out pre_in -> 0 <= last <= 1 ->
  bw_rel P B -> ubsan_halts.Z.DeflateState.ds_pending_out P = 0 -> trel P s2 -> ubsan_halts.Z.TreeModel.tree_lens P ->
  (last <> 0 -> ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.bi_windup (ubsan_halts.Z.Trees.init_block P))
    <= arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf P)) ->
  gl_view (ubsan_halts.Z.FlushBlockModel.tfb_fin last P) = gl_view s ->
  arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.FlushBlockModel.tfb_fin last P)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.FlushBlockModel.tfb_fin last P) =
    ubsan_halts.Z.DeflateState.cset_data_type (ubsan_halts.Z.DeflateState.ds_strm s) dt ->
  dst_rel (ubsan_halts.Z.FlushBlockModel.tfb_fin last P)
    (RtDeflate14.setD_ts (rt_fin last (PngModel.Trees.set_bw B s2)) (RtDeflate14.setD_strm (RtDeflate14.setZ_datatype dt
      (RtDeflate14.d_strm t)) t)) pre_out pre_in.
Proof.
  intros s t pre_out pre_in last P B s2 dt Hrel Hlast HB HPO HT HL HW GL PL ST.
  pose proof Hrel as (Hg & Hl & _ & Hs & _ & Hm).
  destruct (DTreeIfaceLB.br_init_block P (PngModel.Trees.set_bw B s2) (trel_set_bw _ _ _ HT) HL) as (TI & _ & SNI & _ &
    BWI).
  destruct (bw_rel_init_block P B HB) as (BI & POI & LI & _).
  pose proof (ubsan_halts.Z.RefDeflSafeE5.ib_sn _ _ (ubsan_halts.Z.RefDeflSafeE5.init_block_facts P)) as SNP.
  pose proof Hs as (_ & (Hse0 & Hse1) & _ & Hroom & _).
  unfold strm_rel in Hm. cbv zeta in Hm.
  destruct Hm as (M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & _).
  unfold ubsan_halts.Z.FlushBlockModel.tfb_fin, rt_fin in *. cbv zeta in *.
  assert (HL01 : last = 0 \/ last = 1) by lia.
  destruct HL01 as [ -> | -> ]; cbn [negb Z.eqb Pos.eqb] in GL, PL, ST |- *.
  - (* not the last block: [init_block] *)
    destruct (gl_rel s (ubsan_halts.Z.Trees.init_block P) t
                (RtDeflate14.setD_ts (PngModel.Trees.init_block (PngModel.Trees.set_bw B s2)) (RtDeflate14.setD_strm
                  (RtDeflate14.setZ_datatype dt (RtDeflate14.d_strm t)) t))
                GL PL eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [G' L'].
    destruct (gl_fields _ _ GL) as [GLb GLe].
    unfold dst_rel. refine (conj G' (conj L' (conj _ (conj _ (conj _ _))))).
    + rewrite d_ts_setD_ts, BWI, ts_bw_set_bw. exact BI.
    + unfold sym_rel. cbv zeta. rewrite d_ts_setD_ts, SNP, SNI, GLb, GLe, PL.
      refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
      * lia.
      * intros i Hi. lia.
      * exact Hroom.
      * intros Hi. lia.
    + apply tree_rel_trel. rewrite d_ts_setD_ts. exact TI.
    + unfold strm_rel. cbv zeta. rewrite ST.
      cbn [RtDeflate14.d_strm RtDeflate14.setD_ts RtDeflate14.setD_strm RtDeflate14.setZ_datatype RtDeflate14.zs_in
        RtDeflate14.zs_done RtDeflate14.zs_out RtDeflate14.zs_availout
           RtDeflate14.zs_totalin RtDeflate14.zs_totalout RtDeflate14.zs_adler RtDeflate14.zs_datatype].
      autorewrite with s5c_data_type.
      repeat (split; [assumption|]). reflexivity.
  - (* the last block: [init_block], then [bi_windup] *)
    destruct (gl_rel s (ubsan_halts.Z.Trees.bi_windup (ubsan_halts.Z.Trees.init_block P)) t
                (RtDeflate14.setD_ts (PngModel.Trees.set_bw (ZBitsOut.bw_windup (PngModel.Trees.ts_bw
                  (PngModel.Trees.init_block (PngModel.Trees.set_bw B s2))))
                                       (PngModel.Trees.init_block (PngModel.Trees.set_bw B s2)))
                            (RtDeflate14.setD_strm (RtDeflate14.setZ_datatype dt (RtDeflate14.d_strm t)) t))
                GL PL eq_refl eq_refl eq_refl eq_refl eq_refl Hg Hl) as [G' L'].
    destruct (gl_fields _ _ GL) as [GLb GLe].
    unfold dst_rel. refine (conj G' (conj L' (conj _ (conj _ (conj _ _))))).
    + rewrite d_ts_setD_ts, ts_bw_set_bw, BWI, ts_bw_set_bw.
      apply br_bi_windup_fin; [exact BI | rewrite POI; exact HPO | rewrite LI; apply HW; lia].
    + unfold sym_rel. cbv zeta. rewrite d_ts_setD_ts, ts_symnext_set_bw.
      rewrite (ubsan_halts.Z.FlushBlockModel.k_bi_windup _ _ _ ubsan_halts.Z.FlushBlockModel.keeps_sym_next eq_refl),
        SNP, SNI, GLb, GLe, PL.
      refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
      * lia.
      * intros i Hi. lia.
      * exact Hroom.
      * intros Hi. lia.
    + apply tree_rel_trel. rewrite d_ts_setD_ts. apply trel_set_bw.
      apply (trel_nbw (ubsan_halts.Z.Trees.init_block P)); [exact (proj2 (proj2 (bi_windup_frame _))) | exact TI].
    + unfold strm_rel. cbv zeta. rewrite ST.
      cbn [RtDeflate14.d_strm RtDeflate14.setD_ts RtDeflate14.setD_strm RtDeflate14.setZ_datatype RtDeflate14.zs_in
        RtDeflate14.zs_done RtDeflate14.zs_out RtDeflate14.zs_availout
           RtDeflate14.zs_totalin RtDeflate14.zs_totalout RtDeflate14.zs_adler RtDeflate14.zs_datatype].
      autorewrite with s5c_data_type.
      repeat (split; [assumption|]). reflexivity.
Qed.

Theorem br_tr_flush_block' : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 ->
  dst_rel (ubsan_halts.Z.Trees.tr_flush_block s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
    (ubsan_halts.Z.DeflateOverlay.fb_len s) last) (rt_fb_state t last) pre_out pre_in.
Proof.
  intros s t pre_out pre_in last Hrel Hem Hlz Hlast.
  pose proof (fb_entry_of s t pre_out pre_in last Hrel Hem Hlz Hlast) as FE.
  destruct (ubsan_halts.Z.RefDeflSafeE5.FB_CALL_intro ubsan_halts.Z.OverlayCoreL.overlay_core_proof s last FE) as [FO
    FP].
  pose proof (ubsan_halts.Z.RefDeflSafeE3.tree_phase s (ubsan_halts.Z.RefDeflSafeE5.OP s last FE)) as TP.
  destruct (br_fb_trees s t pre_out pre_in last Hrel Hem Hlz Hlast) as (T6 & Emb & L6 & _ & _ & _).
  pose proof (ubsan_halts.Z.RefDeflSafeE5.emit_facts s last FE ubsan_halts.Z.OverlayCoreL.overlay_core_proof) as EF. cbv
    zeta in EF.
  destruct EF as [EM _].
  pose proof (ubsan_halts.Z.RefDeflSafeE5.em_pbl _ _ EM) as PLpre.
  pose proof (ubsan_halts.Z.FlushBlockModel.tr_flush_block_strm s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
    (ubsan_halts.Z.DeflateOverlay.fb_len s) last) as Estrm.
  pose proof (ec_level _ Hem) as Hlev.
  pose proof Hrel as (Hg & Hl & _ & _ & Ht & Hm).
  unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (Glev & Gstr & _).
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (_ & _ & _ & _ & _ & _ & _ & _ & Lbs & _ & _ & _ & Lss & _).
  pose proof Hlz as (_ & _ & _ & _ & W5 & _ & _).
  pose proof (ubsan_halts.Z.RefDeflSafeE5.X6n s last FE) as (_ & _ & _ & _ & _ & _ & _ & _ & P9 & _).
  (* S5's room for the last [bi_windup], from [flush_ok] *)
  assert (POK : last <> 0 ->
    ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.Trees.bi_windup (ubsan_halts.Z.Trees.init_block
      (ubsan_halts.Z.FlushBlockModel.tfb_pre s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
      (ubsan_halts.Z.DeflateOverlay.fb_len s) last)))
    <= arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)).
  { unfold RefDeflFast6.flush_ok in FO. cbv zeta in FO. destruct FO as [SAFE _].
    unfold ubsan_halts.Z.RefFlushBlk13.fb_safe in SAFE. cbv zeta in SAFE. destruct SAFE as (_ & _ & _ & _ & (_ & PO) &
      _). exact PO. }
  (* S5's flush as [tfb_fin] of the branch's bits *)
  rewrite ubsan_halts.Z.FlushBlockModel.tr_flush_block_eq in FP, Estrm |- *.
  rewrite (ubsan_halts.Z.RefDeflSafeE5.tfb_pre_ov s (ubsan_halts.Z.DeflateOverlay.fb_buf s)
    (ubsan_halts.Z.DeflateOverlay.fb_len s) last ltac:(lia)) in FP, Estrm, POK |- *.
  pose proof (ubsan_halts.Z.RefDeflSafeFB.fp_keep _ _ _ FP _ gl_view keeps_gl) as GL. rewrite gl_X0 in GL.
  pose proof (ubsan_halts.Z.RefDeflSafeFB.fp_pbl _ _ _ FP) as PL. rewrite <- (ec_pbl _ Hem) in PL.
  (* the length and the branch *)
  assert (Elen : ubsan_halts.Z.DeflateOverlay.fb_len s = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) -
    RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)).
  { unfold ubsan_halts.Z.DeflateOverlay.fb_len. rewrite Lss, Lbs. apply wrap64_id. lia. }
  assert (EB : ubsan_halts.Z.FlushBlockModel.tfb_branch (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
    (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s)
               = rt_branch (if Z.leb 0 (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))
                            then Some (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t))
                              (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))
                                         (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart
                                           (RtDeflate14.d_ls t)))
                            else None)
                   (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))
                   (Chunk.dg_strategy (RtDeflate14.d_cfg t)) (snd (rt_tp (RtDeflate14.d_ts t)))).
  { rewrite <- Gstr, <- P9, <- Elen.
    apply branch_agree; [exact T6 | exact (ubsan_halts.Z.RefDeflSafeE3.tp_opt _ TP) | exact
      (ubsan_halts.Z.RefDeflSafeE3.tp_stat_range _ TP) | rewrite Elen; lia |].
    unfold ubsan_halts.Z.DeflateOverlay.fb_buf. rewrite Lbs. destruct (0 <=? RtDeflate14.ls_blockstart (RtDeflate14.d_ls
      t)); reflexivity. }
  (* the block's bits *)
  assert (EMR :
    bw_rel (ubsan_halts.Z.FlushBlockModel.tfb_emit (ubsan_halts.Z.FlushBlockModel.tfb_branch
      (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (ubsan_halts.Z.DeflateOverlay.fb_buf s)
      (ubsan_halts.Z.DeflateOverlay.fb_len s)) (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
      (ubsan_halts.Z.DeflateOverlay.ov_mb s)
              (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s) last)
           (rt_emit_bw (ubsan_halts.Z.FlushBlockModel.tfb_branch (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
             (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s))
              (if Z.leb 0 (RtDeflate14.ls_blockstart (RtDeflate14.d_ls t))
               then Some (RtDeflate14.win_take (RtDeflate14.ls_window (RtDeflate14.d_ls t)) (RtDeflate14.ls_blockstart
                 (RtDeflate14.d_ls t))
                            (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls
                              t)))
               else None)
              (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - RtDeflate14.ls_blockstart (RtDeflate14.d_ls t)) last
              (fst (rt_tp (RtDeflate14.d_ts t))) (snd (rt_tp (RtDeflate14.d_ts t))))
    /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.FlushBlockModel.tfb_emit
      (ubsan_halts.Z.FlushBlockModel.tfb_branch (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
      (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s))
      (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
                            (ubsan_halts.Z.DeflateOverlay.ov_mb s) (ubsan_halts.Z.DeflateOverlay.fb_buf s)
                              (ubsan_halts.Z.DeflateOverlay.fb_len s) last) = 0
    /\ nbw (ubsan_halts.Z.FlushBlockModel.tfb_emit (ubsan_halts.Z.FlushBlockModel.tfb_branch
      (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (ubsan_halts.Z.DeflateOverlay.fb_buf s)
      (ubsan_halts.Z.DeflateOverlay.fb_len s)) (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
      (ubsan_halts.Z.DeflateOverlay.ov_mb s)
              (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s) last) = nbw
                (ubsan_halts.Z.DeflateOverlay.ov_X6 s)).
  { destruct (ubsan_halts.Z.RefDeflSafeE5.branch_cases (ubsan_halts.Z.DeflateOverlay.ov_X6 s)
    (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s)) as [Hd|[Hd|Hd]]; rewrite Hd.
    - exact (br_emit_stat s t pre_out pre_in last Hrel Hem Hlz Hlast _ _ _ Hd).
    - rewrite <- Emb. exact (br_emit_dyn s t pre_out pre_in last Hrel Hem Hlz Hlast _ _ Hd).
    - exact (br_emit_sto s t pre_out pre_in last Hrel Hem Hlz Hlast _ Hd). }
  destruct EMR as (EB1 & EB2 & EB3).
  (* the data type *)
  assert (ST : ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.FlushBlockModel.tfb_fin last
    (ubsan_halts.Z.FlushBlockModel.tfb_emit (ubsan_halts.Z.FlushBlockModel.tfb_branch
    (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len
    s))
                 (ubsan_halts.Z.DeflateOverlay.ov_X6 s) (ubsan_halts.Z.DeflateOverlay.ov_mb s)
                   (ubsan_halts.Z.DeflateOverlay.fb_buf s) (ubsan_halts.Z.DeflateOverlay.fb_len s) last))
               = ubsan_halts.Z.DeflateState.cset_data_type (ubsan_halts.Z.DeflateState.ds_strm s)
                   (if RtDeflate14.zs_datatype (RtDeflate14.d_strm t) =? PngModel.Trees.Z_UNKNOWN
                    then PngModel.Trees.detect_data_type (PngModel.Trees.ts_trees (RtDeflate14.d_ts t)
                      PngModel.Trees.TK_L) else RtDeflate14.zs_datatype (RtDeflate14.d_strm t))).
  { rewrite Estrm. replace (0 <? ubsan_halts.Z.DeflateState.ds_level s) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [andb].
    unfold strm_rel in Hm. cbv zeta in Hm. destruct Hm as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Mdt).
    rewrite Mdt, <- (DTreeIfaceLB.br_detect_data_type s (RtDeflate14.d_ts t) Ht).
    assert (EU : PngModel.Trees.Z_UNKNOWN = Z_UNKNOWN) by reflexivity. rewrite EU.
    destruct (ubsan_halts.Z.DeflateState.cs_data_type (ubsan_halts.Z.DeflateState.ds_strm s) =? Z_UNKNOWN); [reflexivity
      | destruct (ubsan_halts.Z.DeflateState.ds_strm s); reflexivity]. }
  (* RT's flush, split the same way *)
  unfold rt_fb_state, rt_fb. cbv zeta.
  rewrite rt_fb_split' by (rewrite <- Glev; lia).
  rewrite <- EB, snd_pair', fst_pair'.
  apply (fin_rel s).
  - exact Hrel.
  - exact Hlast.
  - exact EB1.
  - exact EB2.
  - apply (trel_nbw (ubsan_halts.Z.DeflateOverlay.ov_X6 s)); [exact EB3 | exact T6].
  - apply (tree_lens_nbw (ubsan_halts.Z.DeflateOverlay.ov_X6 s)); [exact EB3 | exact L6].
  - intros HL0. rewrite PLpre, <- (ec_pbl _ Hem). exact (POK HL0).
  - exact GL.
  - exact PL.
  - exact ST.
Qed.

