(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                          with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrSendAll — pair D30 (send half) of           [send_all_trees], S5 vs RT.

    S5's [FlushBlockModel.send_all_trees_eq] writes the dynamic-tree header
    as [sbs_run] over [sat_calls] (the three counts, then one 3-bit length
    per bit-length code in [bl_order]) followed by the two [send_tree]s;
    RT's [send_all_trees] is the same with [sat_ranks] for the lengths.  The
    proof chains [BrSbs.br_sbs_run] and [BrSendTreeLB.br_send_tree'] twice;
    between them [nbw] (every field the tree relation reads) is unchanged,
    since the bit writer touches only [pending_buf], [pending], [bi_buf],
    [bi_valid].

    As in [BrSendTree], the statement adds [lc <= L_CODES] (RT's [send_go]
    fuel; see [BrScanTreeLB.scan_cex]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.ScanModel ubsan_halts.Z.SendModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefSendTree4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees
  Core.Spec.PngModel.ZBitsOut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrSbs Core.Bridge.DEmit.BrSendTreeLB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrTallyLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  The fields the tree relation reads survive the bit writer             *)
(* ------------------------------------------------------------------------- *)

Definition nbw (s : ubsan_halts.Z.DeflateState.deflate_state) :=
  (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl s,
    ubsan_halts.Z.DeflateState.ds_dyn_dtree_fc s, ubsan_halts.Z.DeflateState.ds_dyn_dtree_dl s,
   ubsan_halts.Z.DeflateState.ds_bl_tree_fc s, ubsan_halts.Z.DeflateState.ds_bl_tree_dl s,
     ubsan_halts.Z.DeflateState.ds_bl_count s, ubsan_halts.Z.DeflateState.ds_heap s, ubsan_halts.Z.DeflateState.ds_depth
     s,
   (ubsan_halts.Z.DeflateState.ds_l_max_code s, ubsan_halts.Z.DeflateState.ds_d_max_code s,
     ubsan_halts.Z.DeflateState.ds_bl_max_code s, ubsan_halts.Z.DeflateState.ds_heap_len s,
     ubsan_halts.Z.DeflateState.ds_heap_max s,
    ubsan_halts.Z.DeflateState.ds_opt_len s, ubsan_halts.Z.DeflateState.ds_static_len s,
      ubsan_halts.Z.DeflateState.ds_matches s)).

Lemma nbw_send_bits : forall s v l, nbw (ubsan_halts.Z.Trees.send_bits s v l) = nbw s.
Proof.
  intros s v l. rewrite ubsan_halts.Z.SendModel.send_bits_shape. unfold ubsan_halts.Z.SendModel.upd4, nbw.
  autorewrite with s5f_bi_valid s5f_bi_buf s5f_pending s5f_pending_buf. reflexivity.
Qed.

Lemma nbw_sbs : forall cs s, nbw (ubsan_halts.Z.SendModel.sbs_run s cs) = nbw s.
Proof.
  induction cs as [|[v l] cs IH]; intros s; [reflexivity|]. cbn [ubsan_halts.Z.SendModel.sbs_run]. rewrite IH. apply
    nbw_send_bits.
Qed.

Lemma nbw_send_loop : forall f s t mc n p q c mx mn, 1 <= mn <= 4 ->
  nbw (ubsan_halts.Z.Trees.send_tree_loop f s t mc n p q c mx mn) = nbw s.
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn Hmn; [reflexivity|].
  rewrite ubsan_halts.Z.SendModel.send_loop_S by lia. destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? ubsan_halts.Z.DeflateState.Len s t (n + 1))); [apply IH; exact Hmn|].
  destruct (ubsan_halts.Z.Trees.tree_counts q (ubsan_halts.Z.DeflateState.Len s t (n + 1))) as [mx' mn'] eqn:E.
  destruct (ubsan_halts.Z.ScanModel.tree_counts_range _ _ _ _ E) as [_ Hmn'].
  rewrite IH by lia. apply nbw_sbs.
Qed.

Lemma nbw_send_tree : forall s t mc, nbw (ubsan_halts.Z.Trees.send_tree s t mc) = nbw s.
Proof.
  intros s t mc. unfold ubsan_halts.Z.Trees.send_tree. cbv zeta. destruct (ubsan_halts.Z.DeflateState.Len s t 0 =? 0);
    apply nbw_send_loop; lia.
Qed.

(** Destruct both states down to their fields and identify the viewed ones. *)
Local Ltac nbw_subst :=
  intros s s'; destruct s, s'; intros E; unfold nbw in E; cbn in E; injection E; intros; subst.

Lemma trel_nbw : forall s s', nbw s' = nbw s -> forall ts, trel s ts -> trel s' ts.
Proof. nbw_subst. assumption. Qed.

Lemma tree_lens_nbw : forall s s', nbw s' = nbw s -> ubsan_halts.Z.TreeModel.tree_lens s ->
  ubsan_halts.Z.TreeModel.tree_lens s'.
Proof. nbw_subst. assumption. Qed.

Lemma Len_nbw : forall s s', nbw s' = nbw s -> forall t i, ubsan_halts.Z.DeflateState.Len s' t i =
  ubsan_halts.Z.DeflateState.Len s t i.
Proof.
  intros s s' E t i. destruct s, s'. unfold nbw in E. cbn in E. injection E. intros. subst.
  destruct t; reflexivity.
Qed.

Lemma scan_ok_nbw : forall s s', nbw s' = nbw s -> forall t mc, scan_ok s t mc -> scan_ok s' t mc.
Proof.
  intros s s' E t mc (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|].
  intros i Hi. rewrite (Len_nbw s s' E). apply D. exact Hi.
Qed.

Lemma bl_lens_ok_nbw : forall s s', nbw s' = nbw s -> bl_lens_ok s -> bl_lens_ok s'.
Proof. intros s s' E H i Hi. rewrite (Len_nbw s s' E). apply H. exact Hi. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The header calls on RT's side                                         *)
(* ------------------------------------------------------------------------- *)

Fixpoint rt_bl_calls (bl : PngModel.Trees.Tree) (r : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => []
  | S n' => (PngModel.Trees.t_len bl (PngModel.Trees.bl_order r), 3) :: rt_bl_calls bl (r + 1) n'
  end.

Lemma sat_ranks_eq : forall n fuel r bc bl b, n = Z.to_nat (bc - r) -> (n < fuel)%nat ->
  PngModel.Trees.sat_ranks fuel r bc bl b = rt_sbs b (rt_bl_calls bl r n).
Proof.
  induction n as [|n IH]; intros fuel r bc bl b Hn Hf; (destruct fuel as [|fuel]; [lia|]); cbn
    [PngModel.Trees.sat_ranks].
  - replace (bc <=? r) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (bc <=? r) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [rt_bl_calls rt_sbs]. apply IH; lia.
Qed.

Lemma bl_order_range : forall r, 0 <= r < 19 -> 0 <= PngModel.Trees.bl_order r < 19.
Proof.
  intros r Hr. unfold PngModel.Trees.bl_order, Base.zlist.
  assert (Hall : Forall (fun x => 0 <= x < 19) PngModel.Trees.bl_order_l)
    by (unfold PngModel.Trees.bl_order_l; repeat (constructor; [lia|]); constructor).
  rewrite Forall_forall in Hall. apply Hall. apply nth_In. unfold PngModel.Trees.bl_order_l. cbn [length]. lia.
Qed.

Lemma bl_calls_eq : forall s B n r,
  (forall c, 0 <= c < 19 -> ubsan_halts.Z.DeflateState.Len s ubsan_halts.Z.DeflateState.TB c = PngModel.Trees.t_len B c)
    ->
  0 <= r -> r + Z.of_nat n <= 19 ->
  ubsan_halts.Z.FlushBlockModel.bl_calls s r n = rt_bl_calls B r n.
Proof.
  intros s B n. induction n as [|n IH]; intros r Hl Hr Hn; [reflexivity|].
  cbn [ubsan_halts.Z.FlushBlockModel.bl_calls rt_bl_calls].
  assert (Ho : arr_get ubsan_halts.Z.DeflateState.bl_order_a r = PngModel.Trees.bl_order r).
  { unfold ubsan_halts.Z.DeflateState.bl_order_a, PngModel.Trees.bl_order. rewrite BrTallyLB.arr_of_list_zlist by lia.
    reflexivity. }
  rewrite Ho, Hl by (apply bl_order_range; lia). rewrite (IH (r + 1) Hl) by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem br_send_all_trees' : forall s b ts lc dc bc,
  bw_rel s b -> trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.DeflateState.ds_pending_out s = 0 ->
  lc = ubsan_halts.Z.DeflateState.ds_l_max_code s + 1 -> dc = ubsan_halts.Z.DeflateState.ds_d_max_code s + 1 -> 0 <= bc
    <= 19 -> lc <= ubsan_halts.Z.DeflateState.L_CODES ->
  scan_ok s ubsan_halts.Z.DeflateState.TL (lc - 1) -> scan_ok s ubsan_halts.Z.DeflateState.TD (dc - 1) -> bl_lens_ok s
    ->
  ubsan_halts.Z.SendModel.sbs_ok (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s)) s
    (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc bc) ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s))
    (ubsan_halts.Z.SendModel.sbs_run s (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc bc))
    ubsan_halts.Z.DeflateState.TL (lc - 1) ->
  ubsan_halts.Z.RefSendTree4.send_tree_safe (arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf s))
    (ubsan_halts.Z.Trees.send_tree (ubsan_halts.Z.SendModel.sbs_run s (ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc
      bc)) ubsan_halts.Z.DeflateState.TL (lc - 1)) ubsan_halts.Z.DeflateState.TD (dc - 1) ->
  bw_rel (ubsan_halts.Z.Trees.send_all_trees s lc dc bc) (PngModel.Trees.send_all_trees lc dc bc (PngModel.Trees.set_bw
    b ts))
  /\ ubsan_halts.Z.DeflateState.ds_pending_out (ubsan_halts.Z.Trees.send_all_trees s lc dc bc) = 0
  /\ arr_len (ubsan_halts.Z.DeflateState.ds_pending_buf (ubsan_halts.Z.Trees.send_all_trees s lc dc bc)) = arr_len
    (ubsan_halts.Z.DeflateState.ds_pending_buf s).
Proof.
  intros s b ts lc dc bc Hb H Hl Hpo Hlc Hdc Hbc HlcL HsL HsD Hbll Hsb HstL HstD.
  pose proof H as (_ & _ & _ & _ & _ & T6 & _).
  assert (HlB : forall c, 0 <= c < 19 -> ubsan_halts.Z.DeflateState.Len s ubsan_halts.Z.DeflateState.TB c =
    PngModel.Trees.t_len (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL) c).
  { intros c Hc. unfold ubsan_halts.Z.DeflateState.Len, PngModel.Trees.t_len. cbn [ubsan_halts.Z.DeflateState.tree_dl].
    apply T6. unfold ubsan_halts.Z.DeflateState.BL_CODES. lia. }
  set (cs := ubsan_halts.Z.FlushBlockModel.sat_calls s lc dc bc) in *.
  assert (Ecs : cs = [(lc - 257, 5); (dc - 1, 5); (bc - 4, 4)] ++ rt_bl_calls (PngModel.Trees.ts_trees ts
    PngModel.Trees.TK_BL) 0 (Z.to_nat bc)).
  { subst cs. unfold ubsan_halts.Z.FlushBlockModel.sat_calls. rewrite (bl_calls_eq s (PngModel.Trees.ts_trees ts
    PngModel.Trees.TK_BL)) by (try assumption; lia).
    reflexivity. }
  rewrite ubsan_halts.Z.FlushBlockModel.send_all_trees_eq by lia. fold cs.
  destruct (br_sbs_run cs s b Hb Hpo Hsb) as (R1 & R2 & R3).
  set (s1 := ubsan_halts.Z.SendModel.sbs_run s cs) in *.
  assert (E1 : nbw s1 = nbw s) by apply nbw_sbs.
  destruct (br_send_tree' s1 (rt_sbs b cs) ts ubsan_halts.Z.DeflateState.TL (lc - 1) R1 (trel_nbw s s1 E1 ts H)
              (tree_lens_nbw s s1 E1 Hl) (scan_ok_nbw s s1 E1 _ _ HsL) ltac:(unfold ubsan_halts.Z.DeflateState.L_CODES
                in *; lia)
              (bl_lens_ok_nbw s s1 E1 Hbll) R2 ltac:(rewrite R3; exact HstL)) as (Q1 & Q2 & Q3).
  set (s2 := ubsan_halts.Z.Trees.send_tree s1 ubsan_halts.Z.DeflateState.TL (lc - 1)) in *.
  assert (E2 : nbw s2 = nbw s) by (subst s2; rewrite nbw_send_tree; exact E1).
  assert (HsD' : scan_ok s ubsan_halts.Z.DeflateState.TD (dc - 1)) by exact HsD.
  destruct (br_send_tree' s2 _ ts ubsan_halts.Z.DeflateState.TD (dc - 1) Q1 (trel_nbw s s2 E2 ts H)
              (tree_lens_nbw s s2 E2 Hl) (scan_ok_nbw s s2 E2 _ _ HsD)
              ltac:(destruct HsD' as (_ & _ & HD & _); cbn [ubsan_halts.Z.TreeModel.tsize] in HD; unfold
                ubsan_halts.Z.DeflateState.L_CODES; lia)
              (bl_lens_ok_nbw s s2 E2 Hbll) Q2 ltac:(rewrite Q3, R3; exact HstD)) as (P1 & P2 & P3).
  split; [|split; [exact P2 | rewrite P3, Q3, R3; reflexivity]].
  assert (ERT : PngModel.Trees.send_all_trees lc dc bc (PngModel.Trees.set_bw b ts)
                = PngModel.Trees.send_tree (PngModel.Trees.ts_trees ts PngModel.Trees.TK_D) (dc - 1)
                  (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL)
                    (PngModel.Trees.send_tree (PngModel.Trees.ts_trees ts PngModel.Trees.TK_L) (lc - 1)
                      (PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL) (rt_sbs b cs))).
  { rewrite Ecs, rt_sbs_app. unfold PngModel.Trees.send_all_trees. cbv zeta.
    rewrite (sat_ranks_eq (Z.to_nat bc) _ 0 bc) by (unfold PngModel.Trees.BL_CODES; lia). reflexivity. }
  rewrite ERT. exact P1.
Qed.

