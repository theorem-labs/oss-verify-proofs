(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.DStWin — pair D13 ([deflate_stored]), part 3: the window update after the loop.

    After the loop both models copy the last [used] bytes consumed by the
    call into the window ([deflate.c:1718-1743]): S5 from the call's input
    array ([st_wupd], split by its own [RefDeflStored7] into the three cases
    [st_wupd_sup] / [st_wupd_app] / [st_wupd_sla]), RT from [lastn] of its
    consumed list ([dst_win_update]).  [strm_rel] says the consumed list ends
    with the input array's prefix, so the two byte lists are equal
    ([lastn_slice]).  Then [high_water] ([hw_st] / [dst_highwater]).

    Each keeps [sti] ([pair_wupd], [pair_hw]).

    Ownership: port-small (group D,                         ).  Reviewer: pc-deflate. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG
  Core.Bridge.DMatch.MChainW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6
  ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits Core.Bridge.BrFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.DTrStored Core.Bridge.DEmit.DZHeader Core.Bridge.DEmit.DStKit
  Core.Bridge.DEmit.DStTrip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.MLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MReadBuf.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  Window writes                                                         *)
(* ------------------------------------------------------------------------- *)

Lemma arr_rel_upd : forall (a : arr) w n base (l : list Z),
  arr_rel a w 0 n -> arr_len a = n -> 0 <= base -> base + zlength l <= n ->
  arr_rel (arr_upd a base l) (RtDeflate14.win_blit l base w) 0 n.
Proof.
  intros a w n base l H La Hb Hl i Hi.
  rewrite (arr_get_upd _ _ _ _ 0). unfold RtDeflate14.win_blit, arr_inb, Base.zlist. cbv beta zeta.
  change Chunk.zlen with (@zlength Z). rewrite La.
  destruct (Z.leb_spec base i); destruct (Z.ltb_spec i (base + zlength l));
    destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i n); cbn [andb]; try lia; try reflexivity; apply H; lia.
Qed.

(** S5 slides its window as [arr_upd w 0 (arr_slice w src n)] ([st_wupd_sla]),
    RT as [win_move 0 src n]. *)
Lemma arr_rel_slide : forall (a : arr) w n src cnt,
  arr_rel a w 0 n -> arr_len a = n -> 0 <= src -> 0 <= cnt -> src + cnt <= n ->
  arr_rel (arr_upd a 0 (arr_slice a src cnt)) (RtDeflate14.win_move 0 src cnt w) 0 n.
Proof.
  intros a w n src cnt H La Hs Hc Hn i Hi.
  rewrite (arr_get_upd _ _ _ _ 0). unfold RtDeflate14.win_move, arr_inb. cbv beta.
  rewrite arr_slice_length, La. replace (Z.max 0 cnt) with cnt by lia.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + cnt)); destruct (Z.ltb_spec i n); cbn [andb];
    try lia.
  - unfold arr_slice. rewrite arr_slice_nat_nth by lia. rewrite H by lia. f_equal. lia.
  - apply H. lia.
Qed.

Lemma win_blit_bytes : forall (l : list Z) base w i,
  (forall x, In x l -> 0 <= x < 256) -> 0 <= w i < 256 -> 0 <= RtDeflate14.win_blit l base w i < 256.
Proof.
  intros l base w i Hl Hw. unfold RtDeflate14.win_blit, Base.zlist. cbv beta zeta.
  destruct ((base <=? i) && (i <? base + Chunk.zlen l)); [|exact Hw].
  destruct (Nat.lt_ge_cases (Z.to_nat (i - base)) (length l)) as [Hlt|Hge].
  - apply Hl. apply nth_In. exact Hlt.
  - rewrite nth_overflow by exact Hge. lia.
Qed.

Lemma win_move_bytes_w : forall gw src cnt w i,
  (forall j, 0 <= j < (2 * 2 ^ gw) -> 0 <= w j < 256) -> 0 <= src -> src + cnt <= (2 * 2 ^ gw) -> 0 <= i < (2 * 2 ^ gw) ->
  0 <= RtDeflate14.win_move 0 src cnt w i < 256.
Proof.
  intros gw src cnt w i Hw Hs Hc Hi. unfold RtDeflate14.win_move. cbv beta.
  spow.
  destruct (Z.leb_spec 0 i); destruct (Z.ltb_spec i (0 + cnt)); cbn [andb]; apply Hw; lia.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply sti_to_g; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma win_move_bytes : forall src cnt w i,
  (forall j, 0 <= j < 65536 -> 0 <= w j < 256) -> 0 <= src -> src + cnt <= 65536 -> 0 <= i < 65536 ->
  0 <= RtDeflate14.win_move 0 src cnt w i < 256.
Proof.
  intros. first [ eapply (win_move_bytes_w 15); via_g_close
    | apply s5_geom_of_g; eapply (win_move_bytes_w 15); via_g_close ].
Qed.

Lemma lastn_slice : forall (pre : list Z) (inp : arr) ni k, 0 <= k <= ni ->
  RtDeflate14.lastn k (pre ++ arr_slice inp 0 ni) = arr_slice inp (ni - k) k.
Proof.
  intros pre inp ni k Hk. unfold RtDeflate14.lastn.
  change Chunk.zlen with (@zlength Z). rewrite zlength_app, arr_slice_length.
  replace (Z.to_nat (zlength pre + Z.max 0 ni - k)) with (length pre + Z.to_nat (ni - k))%nat
    by (unfold zlength; lia).
  rewrite skipn_app, skipn_all2 by lia.
  replace (length pre + Z.to_nat (ni - k) - length pre)%nat with (Z.to_nat (ni - k)) by lia.
  cbn [app]. rewrite <- slice_skipn by lia. f_equal; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  A window step: LZ fields and [matches]                                *)
(* ------------------------------------------------------------------------- *)

Lemma nl_matches : forall s t m pre_out pre_in, nl_rel s t pre_out pre_in ->
  nl_rel (ubsan_halts.Z.DeflateState.set_matches s m) (RtDeflate14.setD_ts (PngModel.Trees.set_matches m
    (RtDeflate14.d_ts t)) t) pre_out pre_in.
Proof.
  intros s t m pre_out pre_in H.
  unfold nl_rel, geom_rel, bw_rel, pend_rel, sym_rel, tree_rel, strm_rel, ubsan_halts.Z.DeflateState.sym_buf_get,
    ubsan_halts.Z.DeflateState.cs_output in *.
  cbv zeta in *.
  cbn [RtDeflate14.d_cfg RtDeflate14.d_status RtDeflate14.d_wrap RtDeflate14.d_lastflush RtDeflate14.d_ts
    RtDeflate14.d_strm RtDeflate14.setD_ts PngModel.Trees.set_matches PngModel.Trees.ts_bw
       PngModel.Trees.ts_symnext PngModel.Trees.ts_symbuf PngModel.Trees.ts_trees PngModel.Trees.ts_blcount
         PngModel.Trees.ts_heap PngModel.Trees.ts_depth PngModel.Trees.ts_maxcode PngModel.Trees.ts_heaplen
       PngModel.Trees.ts_heapmax PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches].
  autorewrite with s5f_matches.
  and_hyps. and_goal; first [assumption | reflexivity].
Qed.

Lemma lz_rel_matches : forall s t m, lz_rel s t -> lz_rel (ubsan_halts.Z.DeflateState.set_matches s m) t.
Proof. intros s t m H. unfold lz_rel in *. cbv zeta in *. autorewrite with s5f_matches. exact H. Qed.

Lemma rt_ls_ts : forall l ts t, RtDeflate14.setD_ls l (RtDeflate14.setD_ts ts t) = RtDeflate14.setD_ts ts
  (RtDeflate14.setD_ls l t).
Proof. intros l ts t. destruct t. reflexivity. Qed.

Lemma rt_ts_eta_ls : forall l t, RtDeflate14.setD_ts (RtDeflate14.d_ts t) (RtDeflate14.setD_ls l t) =
  RtDeflate14.setD_ls l t.
Proof. intros l t. destruct t. reflexivity. Qed.

Lemma rt_ss_win : forall a b l, RtDeflate14.setL_strstart a (RtDeflate14.setL_window b l) = RtDeflate14.setL_window b
  (RtDeflate14.setL_strstart a l).
Proof. intros a b l. destruct l. reflexivity. Qed.

Lemma dst_step_m : forall s s' t l m pre_out pre_in,
  dst_rel s t pre_out pre_in -> nonlz_view s' = nonlz_view (ubsan_halts.Z.DeflateState.set_matches s m) ->
  lz_rel s' (RtDeflate14.setD_ls l t) ->
  dst_rel s' (RtDeflate14.setD_ts (PngModel.Trees.set_matches m (RtDeflate14.d_ts t)) (RtDeflate14.setD_ls l t)) pre_out
    pre_in.
Proof.
  intros s s' t l m pre_out pre_in H Hv Hl.
  apply m_dst_split in H as [_ Hn]. apply m_dst_split. split.
  - revert Hl. unfold lz_rel. cbn [RtDeflate14.d_ls RtDeflate14.setD_ts RtDeflate14.setD_ls]. exact (fun H => H).
  - rewrite <- rt_ls_ts. exact (m_nl_frame _ _ _ l pre_out pre_in Hv (nl_matches s t m pre_out pre_in Hn)).
Qed.

Lemma dst_step_0 : forall s s' t l pre_out pre_in,
  dst_rel s t pre_out pre_in -> nonlz_view s' = nonlz_view s -> lz_rel s' (RtDeflate14.setD_ls l t) ->
  dst_rel s' (RtDeflate14.setD_ts (RtDeflate14.d_ts t) (RtDeflate14.setD_ls l t)) pre_out pre_in.
Proof. intros s s' t l pre_out pre_in H Hv Hl. rewrite rt_ts_eta_ls. apply (m_lz_step s); assumption. Qed.

Ltac s5_lz := autorewrite with s5f_block_start s5f_insert s5f_strstart s5f_window s5f_matches s5f_high_water.
Ltac rt_lz :=
  cbn [RtDeflate14.d_cfg RtDeflate14.d_wrap RtDeflate14.d_ls RtDeflate14.d_strm RtDeflate14.d_ts RtDeflate14.setD_ts
    RtDeflate14.setD_ls RtDeflate14.setL_window RtDeflate14.setL_strstart
       RtDeflate14.setL_insert RtDeflate14.setL_blockstart RtDeflate14.setL_highwater RtDeflate14.ls_windowsize
         RtDeflate14.ls_blockstart RtDeflate14.ls_strstart
       RtDeflate14.ls_window RtDeflate14.ls_insert RtDeflate14.ls_highwater].
Ltac sti_tail :=
  s5_lz; rt_lz;
  try first [assumption | lia
             | eapply rb_ok_frame; [| | | eassumption]; reflexivity].


Lemma rt_setD_ts_eta' : forall t, RtDeflate14.setD_ts (RtDeflate14.d_ts t) t = t.
Proof. intros t. destruct t. reflexivity. Qed.

(** Over an abstract window value (a concrete one would let conversion
    unfold [arr_slice] 32768 times). *)
Lemma nonlz_lz4 : forall X w a b c,
  nonlz_view (ubsan_halts.Z.DeflateState.set_block_start (ubsan_halts.Z.DeflateState.set_insert
    (ubsan_halts.Z.DeflateState.set_strstart (ubsan_halts.Z.DeflateState.set_window X w) a) b) c) = nonlz_view X.
Proof. intros. destruct X; reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The window update                                                     *)
(* ------------------------------------------------------------------------- *)

(** The copy of the last [used] input bytes at [strstart], on a state [X]
    that has already slid (or not): the tail both cases share. *)
Definition s5_app (X : ubsan_halts.Z.DeflateState.deflate_state) (used ws : Z) :
  ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.set_block_start
    (ubsan_halts.Z.DeflateState.set_insert
       (ubsan_halts.Z.DeflateState.set_strstart
          (ubsan_halts.Z.DeflateState.set_window X (arr_upd (ubsan_halts.Z.DeflateState.ds_window X)
            (ubsan_halts.Z.DeflateState.ds_strstart X)
                              (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm X))
                                (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm X) - used)
                                used)))
          (ubsan_halts.Z.DeflateState.ds_strstart X + used))
       (ubsan_halts.Z.RefDeflStored5.ins_add (ubsan_halts.Z.DeflateState.ds_insert X) used ws))
    (ubsan_halts.Z.DeflateState.ds_strstart X + used).

Definition rt_app_w (gw : Z) (la : RtDeflate14.LSt) (ts : PngModel.Trees.TSt) (t : RtDeflate14.DSt) (used : Z) :
  RtDeflate14.DSt :=
  let lb := RtDeflate14.setL_window (RtDeflate14.win_blit (RtDeflate14.lastn used (RtDeflate14.zs_done
    (RtDeflate14.d_strm t))) (RtDeflate14.ls_strstart la)
                                        (RtDeflate14.ls_window la)) la in
  let l' := RtDeflate14.setL_insert (RtDeflate14.ls_insert lb + RtDeflate14.zmin used ((2 ^ gw) - RtDeflate14.ls_insert
    lb))
              (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart lb + used) lb) in
  RtDeflate14.setD_ts ts (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart l') l') t).

Definition rt_app (la : RtDeflate14.LSt) (ts : PngModel.Trees.TSt) (t : RtDeflate14.DSt) (used : Z) : RtDeflate14.DSt :=
  let lb := RtDeflate14.setL_window (RtDeflate14.win_blit (RtDeflate14.lastn used (RtDeflate14.zs_done
    (RtDeflate14.d_strm t))) (RtDeflate14.ls_strstart la)
                                        (RtDeflate14.ls_window la)) la in
  let l' := RtDeflate14.setL_insert (RtDeflate14.ls_insert lb + RtDeflate14.zmin used (32768 - RtDeflate14.ls_insert
    lb))
              (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart lb + used) lb) in
  RtDeflate14.setD_ts ts (RtDeflate14.setD_ls (RtDeflate14.setL_blockstart (RtDeflate14.ls_strstart l') l') t).

Lemma s5_app_noslide_w : forall gw s used, used <> 0 -> ubsan_halts.Z.DeflateState.ds_w_size s = (2 ^ gw) -> used < (2 ^
  gw) ->
  used < ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s ->
  ubsan_halts.Z.RefDeflStored6.st_wupd s used = s5_app s used (2 ^ gw).
Proof.
  intros gw s used H0 Hws H1 H2. rewrite (ubsan_halts.Z.RefDeflStored7.st_wupd_app s used H0 ltac:(lia) H2). cbv zeta.
  spow.
  unfold s5_app. s5_lz. rewrite Hws. reflexivity.
Qed.
Lemma s5_app_noslide : forall s used, used <> 0 -> ubsan_halts.Z.DeflateState.ds_w_size s = 32768 -> used < 32768 ->
  used < ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s ->
  ubsan_halts.Z.RefDeflStored6.st_wupd s used = s5_app s used 32768.
Proof.
  intros. first [ eapply (s5_app_noslide_w 15); via_g_close
    | apply s5_geom_of_g; eapply (s5_app_noslide_w 15); via_g_close ].
Qed.

Lemma s5_app_slide_w : forall gw s used, used <> 0 -> ubsan_halts.Z.DeflateState.ds_w_size s = (2 ^ gw) -> used < (2 ^
  gw) ->
  ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s <= used ->
  ubsan_halts.Z.RefDeflStored6.st_wupd s used
  = s5_app (ubsan_halts.Z.RefDeflStored5.sl_fix (ubsan_halts.Z.DeflateState.set_window
    (ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_w_size s))
              (arr_upd (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))) 0
                 (arr_slice (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                   (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s)))
                    (ubsan_halts.Z.DeflateState.ds_w_size s) (ubsan_halts.Z.DeflateState.ds_strstart s -
                      ubsan_halts.Z.DeflateState.ds_w_size s))))) used (2 ^ gw).
Proof.
  intros gw s used H0 Hws H1 H2. rewrite (ubsan_halts.Z.RefDeflStored7.st_wupd_sla s used H0 ltac:(lia) H2). cbv zeta.
  spow.
  generalize (ubsan_halts.Z.RefDeflStored5.sl_fix (ubsan_halts.Z.DeflateState.set_window
    (ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_w_size s))
              (arr_upd (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))) 0
                 (arr_slice (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                   (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s)))
                    (ubsan_halts.Z.DeflateState.ds_w_size s) (ubsan_halts.Z.DeflateState.ds_strstart s -
                      ubsan_halts.Z.DeflateState.ds_w_size s))))) as X3.
  intros X3. unfold s5_app. s5_lz. rewrite Hws. reflexivity.
Qed.
Lemma s5_app_slide : forall s used, used <> 0 -> ubsan_halts.Z.DeflateState.ds_w_size s = 32768 -> used < 32768 ->
  ubsan_halts.Z.DeflateState.ds_window_size s - ubsan_halts.Z.DeflateState.ds_strstart s <= used ->
  ubsan_halts.Z.RefDeflStored6.st_wupd s used
  = s5_app (ubsan_halts.Z.RefDeflStored5.sl_fix (ubsan_halts.Z.DeflateState.set_window
    (ubsan_halts.Z.DeflateState.set_strstart s (ubsan_halts.Z.DeflateState.ds_strstart s -
    ubsan_halts.Z.DeflateState.ds_w_size s))
              (arr_upd (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))) 0
                 (arr_slice (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                   (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s)))
                    (ubsan_halts.Z.DeflateState.ds_w_size s) (ubsan_halts.Z.DeflateState.ds_strstart s -
                      ubsan_halts.Z.DeflateState.ds_w_size s))))) used 32768.
Proof.
  intros. first [ eapply (s5_app_slide_w 15); via_g_close
    | apply s5_geom_of_g; eapply (s5_app_slide_w 15); via_g_close ].
Qed.

Lemma rt_app_noslide_w : forall gw g t used, Chunk.dg_w_size g = (2 ^ gw) -> used <> 0 -> used < (2 ^ gw) ->
  used < RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.dst_win_update g used t = (rt_app_w gw) (RtDeflate14.d_ls t) (RtDeflate14.d_ts t) t used.
Proof.
  intros gw g t used Hws H0 H1 H2. unfold RtDeflate14.dst_win_update, rt_app_w. cbv zeta. rewrite Hws.
  spow.
  replace (used =? 0) with false by (symmetry; apply Z.eqb_neq; exact H0).
  replace ((2 ^ gw) <=? used) with false by (symmetry; apply Z.leb_gt; lia).
  replace (RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <=? used) with
    false
    by (symmetry; apply Z.leb_gt; lia).
  reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma rt_app_noslide : forall g t used, Chunk.dg_w_size g = 32768 -> used <> 0 -> used < 32768 ->
  used < RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  RtDeflate14.dst_win_update g used t = rt_app (RtDeflate14.d_ls t) (RtDeflate14.d_ts t) t used.
Proof.
  intros g t used Hws H0 H1 H2. exact (rt_app_noslide_w 15 g t used Hws H0 H1 H2).
Qed.

Lemma rt_app_slide_w : forall gw g t used, Chunk.dg_w_size g = (2 ^ gw) -> used <> 0 -> used < (2 ^ gw) ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= used ->
  let ss := RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw) in
  let l1 := RtDeflate14.setL_strstart ss (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) ss
    (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)) in
  RtDeflate14.dst_win_update g used t
  = (rt_app_w gw) (if ss <? RtDeflate14.ls_insert l1 then RtDeflate14.setL_insert ss l1 else l1)
           (if PngModel.Trees.ts_matches (RtDeflate14.d_ts t) <? 2
            then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts t) + 1) (RtDeflate14.d_ts t)
              else RtDeflate14.d_ts t) t used.
Proof.
  intros gw g t used Hws H0 H1 H2. cbv zeta. unfold RtDeflate14.dst_win_update, rt_app_w. cbv zeta. rewrite Hws.
  spow.
  replace (used =? 0) with false by (symmetry; apply Z.eqb_neq; exact H0).
  replace ((2 ^ gw) <=? used) with false by (symmetry; apply Z.leb_gt; lia).
  replace (RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <=? used) with
    true
    by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.
(* Corollary of the general lemma above. *)
Lemma rt_app_slide : forall g t used, Chunk.dg_w_size g = 32768 -> used <> 0 -> used < 32768 ->
  RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= used ->
  let ss := RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - 32768 in
  let l1 := RtDeflate14.setL_strstart ss (RtDeflate14.setL_window (RtDeflate14.win_move 0 32768 ss
    (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)) in
  RtDeflate14.dst_win_update g used t
  = rt_app (if ss <? RtDeflate14.ls_insert l1 then RtDeflate14.setL_insert ss l1 else l1)
           (if PngModel.Trees.ts_matches (RtDeflate14.d_ts t) <? 2
            then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts t) + 1) (RtDeflate14.d_ts t)
              else RtDeflate14.d_ts t) t used.
Proof.
  intros g t used Hws H0 H1 H2. exact (rt_app_slide_w 15 g t used Hws H0 H1 H2).
Qed.

Lemma lz_rel_ts : forall s l ts t, lz_rel s (RtDeflate14.setD_ls l t) -> lz_rel s (RtDeflate14.setD_ts ts
  (RtDeflate14.setD_ls l t)).
Proof. intros s l ts t H. revert H. unfold lz_rel. cbn [RtDeflate14.d_ls RtDeflate14.setD_ts RtDeflate14.setD_ls]. exact
  (fun H => H). Qed.

(** The shared tail, from any [X] related on its LZ fields to [la] and on the
    rest to [ts]. *)
(** The shared tail, from any [X] related on its LZ fields to [la] and on the
    rest to [ts]. *)
Lemma pair_app_w : forall gw gm s t pre_out pre_in X la ts used,
  (sti_g gw gm) s t pre_out pre_in -> 0 < used < (2 ^ gw) -> used <= ubsan_halts.Z.DeflateState.cs_next_in
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  lz_rel X (RtDeflate14.setD_ls la t) -> nl_rel X (RtDeflate14.setD_ts ts t) pre_out pre_in ->
  ubsan_halts.Z.DeflateState.ds_pending X = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out X = 0 -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid X <= 7 -> ubsan_halts.Z.DeflateState.ds_sym_next X = 0 ->
  ubsan_halts.Z.DeflateState.ds_strm X = ubsan_halts.Z.DeflateState.ds_strm s -> arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf X) = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  RtDeflate14.ls_windowsize la = (2 * 2 ^ gw) -> 0 <= RtDeflate14.ls_strstart la -> RtDeflate14.ls_strstart la + used <=
    (2 * 2 ^ gw) ->
  RtDeflate14.ls_strstart la + used <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) -> 0 <=
    RtDeflate14.ls_insert la <= (2 ^ gw) ->
  (forall i, 0 <= i < (2 * 2 ^ gw) -> 0 <= RtDeflate14.ls_window la i < 256) ->
  (sti_g gw gm) (s5_app X used (2 ^ gw)) ((rt_app_w gw) la ts t used) pre_out pre_in.
Proof.
  intros gw gm s t pre_out pre_in X la ts used Si Hu Hun Hlz Hnl Hp Hpo Hbv Hsn Hst Hpb Hwsz Hss0 Hss Hdone Hins Hwin.
  spow.
  pose proof Si as [Hrel _ _ _ _ Hao Hto Hroom Hc Hrb _ _ _ _ Hinl _ _].
  pose proof Hrel as (_ & _ & _ & _ & _ & Hstr).
  pose proof Hstr as Hst'. unfold strm_rel in Hst'. cbv zeta in Hst'.
  destruct Hst' as (Hni & Hai & Hfit & Hby & _ & Hdn & _).
  assert (Hlast : RtDeflate14.lastn used (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                  = arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm X))
                    (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm X) - used) used).
  { rewrite Hst, Hdn. apply lastn_slice. lia. }
  assert (Hslb : forall x, In x (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm X))
    (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm X) - used) used) ->
                 0 <= x < 256).
  { intros x Hx. rewrite Hst in Hx.
    assert (Hk1 : 0 <= ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - used) by lia.
    assert (Hk2 : ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - used + used <= arr_len
      (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
    exact (MReadBuf.m_slice_bytes _ _ _ Hby Hk1 Hk2 x Hx). }
  pose proof (lzr_ss _ _ Hlz) as Ess. pose proof (lzr_ins _ _ Hlz) as Eins.
  pose proof (lzr_win _ _ Hlz) as Rw. pose proof (lzr_wlen _ _ Hlz) as Lw.
  cbn [RtDeflate14.d_ls RtDeflate14.setD_ls] in Ess, Eins, Rw, Lw.
  assert (Ein : ubsan_halts.Z.RefDeflStored5.ins_add (ubsan_halts.Z.DeflateState.ds_insert X) used (2 ^ gw)
                = RtDeflate14.ls_insert la + RtDeflate14.zmin used ((2 ^ gw) - RtDeflate14.ls_insert la)).
  { unfold ubsan_halts.Z.RefDeflStored5.ins_add, ubsan_halts.Z.DeflateBlk.MIN, RtDeflate14.zmin. rewrite Eins, wrap32_id
    by lia. reflexivity. }
  assert (Hnv : nonlz_view (s5_app X used (2 ^ gw)) = nonlz_view X) by (unfold s5_app; destruct X; reflexivity).
  apply (mkSti_g gw gm).
  - apply m_dst_split. split.
    + unfold rt_app_w. cbv zeta. apply lz_rel_ts. unfold s5_app.
      apply lz_set_block_start; [|rt_lz; rewrite Ess; reflexivity].
      apply lz_set_insert; [|rt_lz; exact Ein].
      apply lz_set_strstart; [|rt_lz; rewrite Ess; reflexivity].
      apply lz_set_window; [exact Hlz | rewrite arr_len_upd; reflexivity |].
      rewrite Hlast, Ess. apply arr_rel_upd; [exact Rw | exact Lw | exact Hss0 |].
      rewrite arr_slice_length. lia.
    + unfold rt_app_w. cbv zeta. rewrite <- rt_ls_ts. exact (m_nl_frame _ _ _ _ pre_out pre_in Hnv Hnl).
  - unfold s5_app. s5_lz. exact Hp.
  - unfold s5_app. s5_lz. exact Hpo.
  - unfold s5_app. s5_lz. exact Hbv.
  - unfold s5_app. s5_lz. exact Hsn.
  - unfold s5_app. s5_lz. rewrite Hst. exact Hao.
  - unfold s5_app. s5_lz. rewrite Hst. exact Hto.
  - unfold s5_app. s5_lz. rewrite Hst, Hpb. exact Hroom.
  - unfold rt_app_w. cbv zeta. rt_lz. exact Hc.
  - unfold rt_app_w. cbv zeta. eapply rb_ok_frame; [| | | exact Hrb]; reflexivity.
  - unfold rt_app_w. cbv zeta. rt_lz. exact Hwsz.
  - unfold rt_app_w. cbv zeta. rt_lz. lia.
  - unfold rt_app_w. cbv zeta. rt_lz. exact Hss.
  - unfold rt_app_w. cbv zeta. rt_lz. exact Hdone.
  - unfold rt_app_w. cbv zeta. rt_lz. exact Hinl.
  - unfold rt_app_w. cbv zeta. rt_lz. intros i Hi. rewrite Hlast.
    apply win_blit_bytes; [exact Hslb | apply Hwin; exact Hi].
  - unfold rt_app_w. cbv zeta. rt_lz. unfold RtDeflate14.zmin.
    destruct (Z.ltb_spec ((2 ^ gw) - RtDeflate14.ls_insert la) used); lia.
Qed.
(* Corollary of the general lemma above. *)
Lemma pair_app : forall s t pre_out pre_in X la ts used,
  sti s t pre_out pre_in -> 0 < used < 32768 -> used <= ubsan_halts.Z.DeflateState.cs_next_in
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  lz_rel X (RtDeflate14.setD_ls la t) -> nl_rel X (RtDeflate14.setD_ts ts t) pre_out pre_in ->
  ubsan_halts.Z.DeflateState.ds_pending X = 0 -> ubsan_halts.Z.DeflateState.ds_pending_out X = 0 -> 0 <=
    ubsan_halts.Z.DeflateState.ds_bi_valid X <= 7 -> ubsan_halts.Z.DeflateState.ds_sym_next X = 0 ->
  ubsan_halts.Z.DeflateState.ds_strm X = ubsan_halts.Z.DeflateState.ds_strm s -> arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf X) = arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s) ->
  RtDeflate14.ls_windowsize la = 65536 -> 0 <= RtDeflate14.ls_strstart la -> RtDeflate14.ls_strstart la + used <= 65536
    ->
  RtDeflate14.ls_strstart la + used <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) -> 0 <=
    RtDeflate14.ls_insert la <= 32768 ->
  (forall i, 0 <= i < 65536 -> 0 <= RtDeflate14.ls_window la i < 256) ->
  sti (s5_app X used 32768) (rt_app la ts t used) pre_out pre_in.
Proof.
  intros s t pre_out pre_in X la ts used Si Hu Hun Hlz Hnl Hp Hpo Hbv Hsn Hst Hpb Hwsz Hss0 Hss Hdone Hins Hwin.
  pose proof (pair_app_w 15 8 s t pre_out pre_in X la ts used (sti_to_g _ _ _ _ Si) Hu Hun Hlz Hnl Hp Hpo Hbv Hsn
                Hst Hpb Hwsz Hss0 Hss Hdone Hins Hwin) as S.
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(** The slide of the window by [w_size] before the copy. *)
(** The slide of the window by [w_size] before the copy. *)
Lemma slide_facts_w : forall gw gm s t pre_out pre_in, (sti_g gw gm) s t pre_out pre_in ->
  (2 ^ gw) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  let X2 := ubsan_halts.Z.DeflateState.set_window (ubsan_halts.Z.DeflateState.set_strstart s
    (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))
              (arr_upd (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))) 0
                 (arr_slice (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                   (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s)))
                    (ubsan_halts.Z.DeflateState.ds_w_size s) (ubsan_halts.Z.DeflateState.ds_strstart s -
                      ubsan_halts.Z.DeflateState.ds_w_size s))) in
  let ss := RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw) in
  let l1 := RtDeflate14.setL_strstart ss (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) ss
    (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)) in
  let la := if ss <? RtDeflate14.ls_insert l1 then RtDeflate14.setL_insert ss l1 else l1 in
  let ts := if PngModel.Trees.ts_matches (RtDeflate14.d_ts t) <? 2
            then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts t) + 1) (RtDeflate14.d_ts t)
              else RtDeflate14.d_ts t in
  lz_rel (ubsan_halts.Z.RefDeflStored5.sl_fix X2) (RtDeflate14.setD_ls la t) /\ nl_rel
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) (RtDeflate14.setD_ts ts t) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.RefDeflStored5.sl_fix X2) =
    ubsan_halts.Z.DeflateState.ds_pending s /\ ubsan_halts.Z.DeflateState.ds_pending_out
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.RefDeflStored5.sl_fix X2) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s /\ ubsan_halts.Z.DeflateState.ds_sym_next
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_sym_next s
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_strm s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.RefDeflStored5.sl_fix X2)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros gw gm s t pre_out pre_in Si H32. cbv zeta.
  spow.
  pose proof Si as [Hrel _ _ _ _ _ _ _ Hc _ Hwsz _ Hss _ _ _ _].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc)
    as (Ews & _ & _ & Ewsz & Ewl & Ess & _ & _ & _ & _ & _ & Eins & _ & Emt & _).
  pose proof Hrel as (_ & Hlz & _). apply m_dst_split in Hrel as [_ Hnl].
  pose proof (lzr_win _ _ Hlz) as Rw.
  rewrite Ews, Ess.
  match goal with |- context [ubsan_halts.Z.RefDeflStored5.sl_fix ?X] => remember X as X2 eqn:EX2 end.
  assert (FX : ubsan_halts.Z.DeflateState.ds_matches X2 = PngModel.Trees.ts_matches (RtDeflate14.d_ts t)
               /\ ubsan_halts.Z.DeflateState.ds_strstart X2 = RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw)
               /\ ubsan_halts.Z.DeflateState.ds_insert X2 = RtDeflate14.ls_insert (RtDeflate14.d_ls t)).
  { subst X2. s5_lz. split; [exact Emt|]. split; [reflexivity|exact Eins]. }
  destruct FX as (FXm & FXs & FXi).
  assert (Hlz2 : lz_rel X2 (RtDeflate14.setD_ls (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
    - (2 ^ gw))
                    (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) (RtDeflate14.ls_strstart (RtDeflate14.d_ls
                      t) - (2 ^ gw))
                       (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t))) t)).
  { subst X2. rewrite rt_ss_win.
    apply lz_set_window.
    - apply lz_set_strstart; [rewrite rt_setD_ls_eta; exact Hlz | reflexivity].
    - rewrite arr_len_upd. reflexivity.
    - s5_lz. rt_lz. rewrite Hwsz in Rw |- *.
      apply arr_rel_slide; [exact Rw | rewrite (lzr_wlen _ _ Hlz); exact Hwsz | lia | lia | lia]. }
  assert (Hv2 : nonlz_view X2 = nonlz_view s) by (subst X2; destruct s; reflexivity).
  assert (Hnl2 : nl_rel X2 t pre_out pre_in).
  { rewrite <- (rt_setD_ls_eta t). exact (m_nl_frame _ _ _ _ pre_out pre_in Hv2 Hnl). }
  assert (Fr : ubsan_halts.Z.DeflateState.ds_pending X2 = ubsan_halts.Z.DeflateState.ds_pending s /\
    ubsan_halts.Z.DeflateState.ds_pending_out X2 = ubsan_halts.Z.DeflateState.ds_pending_out s
               /\ ubsan_halts.Z.DeflateState.ds_bi_valid X2 = ubsan_halts.Z.DeflateState.ds_bi_valid s /\
                 ubsan_halts.Z.DeflateState.ds_sym_next X2 = ubsan_halts.Z.DeflateState.ds_sym_next s
               /\ ubsan_halts.Z.DeflateState.ds_strm X2 = ubsan_halts.Z.DeflateState.ds_strm s
               /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf X2) = arr_len
                 (ubsan_halts.Z.DeflateState.ds_pending_buf s))
    by (subst X2; s5_lz; repeat split; reflexivity).
  clear EX2.
  assert (Eli : RtDeflate14.ls_insert (RtDeflate14.setL_strstart (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^
    gw))
                  (RtDeflate14.setL_window (RtDeflate14.win_move 0 (2 ^ gw) (RtDeflate14.ls_strstart (RtDeflate14.d_ls
                    t) - (2 ^ gw))
                                     (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)))
                = RtDeflate14.ls_insert (RtDeflate14.d_ls t)) by reflexivity.
  rewrite Eli.
  unfold ubsan_halts.Z.RefDeflStored5.sl_fix. cbv zeta. rewrite FXm.
  destruct (Z.ltb_spec (PngModel.Trees.ts_matches (RtDeflate14.d_ts t)) 2) as [M|M]; cbv beta iota; s5_lz; rewrite ?FXs,
    ?FXi;
    destruct (Z.ltb_spec (RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - (2 ^ gw)) (RtDeflate14.ls_insert
      (RtDeflate14.d_ls t))) as [I|I];
    cbv beta iota; s5_lz.
  - split; [apply lz_set_insert; [apply lz_rel_matches; exact Hlz2 | reflexivity]|].
    split; [|exact Fr].
    rewrite <- (rt_setD_ls_eta (RtDeflate14.setD_ts (PngModel.Trees.set_matches (PngModel.Trees.ts_matches
      (RtDeflate14.d_ts t) + 1) (RtDeflate14.d_ts t)) t)).
    refine (m_nl_frame _ _ _ _ pre_out pre_in _ (nl_matches X2 t _ pre_out pre_in Hnl2)).
    destruct X2; reflexivity.
  - split; [apply lz_rel_matches; exact Hlz2|].
    split; [|exact Fr]. exact (nl_matches X2 t _ pre_out pre_in Hnl2).
  - split; [apply lz_set_insert; [exact Hlz2 | reflexivity]|].
    split; [|exact Fr].
    rewrite (rt_setD_ts_eta' t). rewrite <- (rt_setD_ls_eta t).
    refine (m_nl_frame _ _ _ _ pre_out pre_in _ Hnl2). destruct X2; reflexivity.
  - split; [exact Hlz2|]. split; [|exact Fr]. rewrite (rt_setD_ts_eta' t). exact Hnl2.
Qed.
Lemma slide_facts : forall s t pre_out pre_in, sti s t pre_out pre_in ->
  32768 <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t) ->
  let X2 := ubsan_halts.Z.DeflateState.set_window (ubsan_halts.Z.DeflateState.set_strstart s
    (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))
              (arr_upd (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s))) 0
                 (arr_slice (ubsan_halts.Z.DeflateState.ds_window (ubsan_halts.Z.DeflateState.set_strstart s
                   (ubsan_halts.Z.DeflateState.ds_strstart s - ubsan_halts.Z.DeflateState.ds_w_size s)))
                    (ubsan_halts.Z.DeflateState.ds_w_size s) (ubsan_halts.Z.DeflateState.ds_strstart s -
                      ubsan_halts.Z.DeflateState.ds_w_size s))) in
  let ss := RtDeflate14.ls_strstart (RtDeflate14.d_ls t) - 32768 in
  let l1 := RtDeflate14.setL_strstart ss (RtDeflate14.setL_window (RtDeflate14.win_move 0 32768 ss
    (RtDeflate14.ls_window (RtDeflate14.d_ls t))) (RtDeflate14.d_ls t)) in
  let la := if ss <? RtDeflate14.ls_insert l1 then RtDeflate14.setL_insert ss l1 else l1 in
  let ts := if PngModel.Trees.ts_matches (RtDeflate14.d_ts t) <? 2
            then PngModel.Trees.set_matches (PngModel.Trees.ts_matches (RtDeflate14.d_ts t) + 1) (RtDeflate14.d_ts t)
              else RtDeflate14.d_ts t in
  lz_rel (ubsan_halts.Z.RefDeflStored5.sl_fix X2) (RtDeflate14.setD_ls la t) /\ nl_rel
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) (RtDeflate14.setD_ts ts t) pre_out pre_in
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.RefDeflStored5.sl_fix X2) =
    ubsan_halts.Z.DeflateState.ds_pending s /\ ubsan_halts.Z.DeflateState.ds_pending_out
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_pending_out s
  /\ ubsan_halts.Z.DeflateState.ds_bi_valid (ubsan_halts.Z.RefDeflStored5.sl_fix X2) =
    ubsan_halts.Z.DeflateState.ds_bi_valid s /\ ubsan_halts.Z.DeflateState.ds_sym_next
    (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_sym_next s
  /\ ubsan_halts.Z.DeflateState.ds_strm (ubsan_halts.Z.RefDeflStored5.sl_fix X2) = ubsan_halts.Z.DeflateState.ds_strm s
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.RefDeflStored5.sl_fix X2)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros. first [ eapply (slide_facts_w 15 8); via_g_close
    | apply s5_geom_of_g; eapply (slide_facts_w 15 8); via_g_close ].
Qed.

Theorem pair_wupd_w : forall gw gm s t pre_out pre_in used g,
  (sti_g gw gm) s t pre_out pre_in -> Chunk.dg_w_size g = (2 ^ gw) -> 0 <= used <= ubsan_halts.Z.DeflateState.cs_next_in
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + used <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) ->
  (sti_g gw gm) (ubsan_halts.Z.RefDeflStored6.st_wupd s used) (RtDeflate14.dst_win_update g used t) pre_out pre_in.
Proof.
  intros gw gm s t pre_out pre_in used g Si Cws Hu Hsd.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc)
    as (Ews & _ & _ & Ewsz & Ewl & Ess & Ebs & _ & _ & _ & _ & Eins & _ & Emt & _).
  pose proof (zlen_done_rel _ _ _ _ Hrel) as D0.
  assert (Hzp : 0 <= Chunk.zlen pre_in) by (unfold Chunk.zlen; lia).
  pose proof Hrel as (_ & Hlz & _ & _ & _ & Hst).
  pose proof Hst as Hst'. unfold strm_rel in Hst'. cbv zeta in Hst'.
  destruct Hst' as (Hni & Hai & Hfit & Hby & _ & Hdn & _).
  pose proof (lzr_win _ _ Hlz) as Rw.
  destruct (Z.eqb_spec used 0) as [U0|U0].
  { subst used. rewrite ubsan_halts.Z.RefDeflStored7.st_wupd_0. unfold RtDeflate14.dst_win_update. cbn [Z.eqb]. exact
    Si. }
  destruct (Z_le_gt_dec (2 ^ gw) used) as [UA|UB].
  - (* the whole window comes from the input *)
    assert (Hlast : RtDeflate14.lastn (2 ^ gw) (RtDeflate14.zs_done (RtDeflate14.d_strm t))
                    = arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))
                      (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - (2 ^ gw)) (2 ^
                      gw))
      by (rewrite Hdn; apply lastn_slice; lia).
    assert (Hslb : forall x, In x (arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm
      s)) (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - (2 ^ gw)) (2 ^ gw)) ->
                   0 <= x < 256).
    { intros x Hx.
      assert (Hk1 : 0 <= ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - (2 ^ gw)) by
        lia.
      assert (Hk2 : ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s) - (2 ^ gw) + (2 ^ gw)
        <= arr_len (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s))) by lia.
      exact (MReadBuf.m_slice_bytes _ _ _ Hby Hk1 Hk2 x Hx). }
    unfold RtDeflate14.dst_win_update. cbv zeta.
    replace (used =? 0) with false by (symmetry; apply Z.eqb_neq; exact U0).
    rewrite Cws. cbv beta iota.
    rewrite (ubsan_halts.Z.RefDeflStored7.st_wupd_sup s used U0 ltac:(lia)). cbv zeta.
    replace ((2 ^ gw) <=? used) with true by (symmetry; apply Z.leb_le; lia). cbv beta iota.
    autorewrite with s5f_matches. rewrite Ews.
    apply (mkSti_g gw gm); [|sti_tail ..].
    + apply (dst_step_m s); [exact Hrel | apply nonlz_lz4 |].
      apply lz_set_block_start; [|reflexivity].
      apply lz_set_insert; [|reflexivity].
      apply lz_set_strstart; [|reflexivity].
      apply lz_set_window.
      * apply lz_rel_matches. rewrite rt_setD_ls_eta. exact Hlz.
      * rewrite arr_len_upd. autorewrite with s5f_matches. reflexivity.
      * rewrite Hlast. apply arr_rel_upd; [exact Rw | exact (lzr_wlen _ _ Hlz) | lia |].
        rewrite arr_slice_length. lia.
    + intros i Hi. rewrite Hlast. apply win_blit_bytes; [exact Hslb | apply Hwin; exact Hi].
  - destruct (Z_le_gt_dec (RtDeflate14.ls_windowsize (RtDeflate14.d_ls t) - RtDeflate14.ls_strstart (RtDeflate14.d_ls
    t)) used) as [SL|NS].
    + (* the window slides first *)
      rewrite ((s5_app_slide_w gw) s used U0 Ews ltac:(lia) ltac:(lia)).
      pose proof ((rt_app_slide_w gw) g t used Cws U0 ltac:(lia) SL) as ER. cbv zeta in ER. rewrite ER. clear ER.
      destruct ((slide_facts_w gw gm) s t pre_out pre_in Si ltac:(lia)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      rewrite Ews in F1, F2, F3, F4, F5, F6, F7, F8 |- *.
      apply ((pair_app_w gw gm) s t pre_out pre_in _ _ _ used Si ltac:(lia) ltac:(lia) F1 F2);
        try (rewrite ?F3, ?F4, ?F5, ?F6, ?F7, ?F8; first [assumption | reflexivity]);
        rt_lz; match goal with |- context [if ?c then _ else _] => destruct c end; rt_lz; try lia;
        (intros i Hi; apply (win_move_bytes_w gw); [exact Hwin | lia | lia | exact Hi]).
    + (* no slide *)
      rewrite ((s5_app_noslide_w gw) s used U0 Ews ltac:(lia) ltac:(lia)).
      rewrite ((rt_app_noslide_w gw) g t used Cws U0 ltac:(lia) ltac:(lia)).
      apply ((pair_app_w gw gm) s t pre_out pre_in s (RtDeflate14.d_ls t) (RtDeflate14.d_ts t) used Si ltac:(lia)
        ltac:(lia));
        try assumption; try reflexivity; try lia.
      all: first [rewrite rt_setD_ls_eta; exact Hlz
                 | rewrite (rt_setD_ts_eta' t); apply m_dst_split in Hrel as [_ Hn]; exact Hn].
Qed.
(* Corollary of the general lemma above. *)
Theorem pair_wupd : forall s t pre_out pre_in used g,
  sti s t pre_out pre_in -> Chunk.dg_w_size g = 32768 -> 0 <= used <= ubsan_halts.Z.DeflateState.cs_next_in
    (ubsan_halts.Z.DeflateState.ds_strm s) ->
  RtDeflate14.ls_strstart (RtDeflate14.d_ls t) + used <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) ->
  sti (ubsan_halts.Z.RefDeflStored6.st_wupd s used) (RtDeflate14.dst_win_update g used t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in used g Si Cws Hu Hsd.
  pose proof (pair_wupd_w 15 8 s t pre_out pre_in used g (sti_to_g _ _ _ _ Si) Cws Hu Hsd) as S.
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite RtParamsFacts.cf_dst_win.
  exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  [high_water]                                                          *)
(* ------------------------------------------------------------------------- *)

Theorem pair_hw_w : forall gw gm s t pre_out pre_in, (sti_g gw gm) s t pre_out pre_in ->
  (sti_g gw gm) (ubsan_halts.Z.RefDeflStored5.hw_st s) (RtDeflate14.dst_highwater t) pre_out pre_in.
Proof.
  intros gw gm s t pre_out pre_in Si.
  spow.
  pose proof Si as [Hrel Hp Hpo Hbv Hsn Hao Hto Hroom Hc Hrb Hwsz Hbs Hss Hdone Hinl Hwin Hins].
  destruct ((rel_view_g gw gm) _ _ _ _ Hrel Hc) as (_ & _ & _ & _ & _ & Ess & _ & _ & _ & _ & _ & _ & Ehw & _).
  pose proof Hrel as (_ & Hlz & _).
  unfold ubsan_halts.Z.RefDeflStored5.hw_st, RtDeflate14.dst_highwater. rewrite Ehw, Ess.
  destruct (Z.ltb_spec (RtDeflate14.ls_highwater (RtDeflate14.d_ls t)) (RtDeflate14.ls_strstart (RtDeflate14.d_ls t)));
    [|exact Si].
  apply (mkSti_g gw gm); [|sti_tail ..].
  apply (m_lz_step s); [exact Hrel | destruct s; reflexivity |].
  apply lz_set_high_water; [rewrite rt_setD_ls_eta; exact Hlz | reflexivity].
Qed.
(* Corollary of the general lemma above. *)
Theorem pair_hw : forall s t pre_out pre_in, sti s t pre_out pre_in ->
  sti (ubsan_halts.Z.RefDeflStored5.hw_st s) (RtDeflate14.dst_highwater t) pre_out pre_in.
Proof.
  intros s t pre_out pre_in Si.
  pose proof (pair_hw_w 15 8 s t pre_out pre_in (sti_to_g _ _ _ _ Si)) as S.
  destruct S. constructor; try assumption.
  apply cfg_facts_of_g; [assumption|]. rewrite RtParamsFacts.cf_dst_hw.
  exact (cf_wrap _ (si_cfg _ _ _ _ Si)).
Qed.
