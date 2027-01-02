(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                         with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrBlTree — pair D30 (build half): [build_bl_tree], S5 vs RT.

    [build_bl_tree] is two [scan_tree]s ([BrScanTree]), a [build_tree] on
    the bit-length tree ([BrBuildTree]), the scan for the last non-zero
    bit-length code in [bl_order], and an [opt_len] update; both models
    run the same steps.  The extra facts this composition needs are S5
    frames: a [scan_tree] keeps every tree array's length ([scan_tree_lens]),
    and the other trees' lengths and max codes, which [trel] carries. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB Core.Bridge.DEmit.BrScanTreeLB Core.Bridge.DEmit.BrBuildTreeLB
  Core.Bridge.DEmit.BrTallyLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1.  S5 frames for [scan_tree]                                             *)
(* ------------------------------------------------------------------------- *)

Ltac split_ifs := repeat match goal with |- context [if ?c then _ else _] => destruct c end.

Lemma set_Freq_TB_lens : forall s n v, ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.TreeModel.tree_lens
  (ubsan_halts.Z.DeflateState.set_Freq s ubsan_halts.Z.DeflateState.TB n v).
Proof.
  intros s n v H. unfold ubsan_halts.Z.DeflateState.set_Freq. cbn [ubsan_halts.Z.DeflateState.set_tree_fc
    ubsan_halts.Z.DeflateState.tree_fc]. unfold ubsan_halts.Z.TreeModel.tree_lens in *.
  autorewrite with s5f_bl_tree_fc. rewrite arr_len_set. exact H.
Qed.

Lemma scan_loop_lens : forall f s t mc n p q c mx mn,
  ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.TreeModel.tree_lens (ubsan_halts.Z.Trees.scan_tree_loop f s t mc
    n p q c mx mn).
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn H; cbn [ubsan_halts.Z.Trees.scan_tree_loop]; [exact H|].
  destruct (n <=? mc); [|exact H]. cbv zeta.
  destruct (_ && _); [apply IH; exact H|].
  destruct (ubsan_halts.Z.Trees.tree_counts _ _) as [mx' mn']. apply IH.
  split_ifs; repeat apply set_Freq_TB_lens; exact H.
Qed.

Lemma scan_tree_lens : forall s t mc, ubsan_halts.Z.TreeModel.tree_lens s -> ubsan_halts.Z.TreeModel.tree_lens
  (ubsan_halts.Z.Trees.scan_tree s t mc).
Proof.
  intros s t mc H. unfold ubsan_halts.Z.Trees.scan_tree. cbv zeta.
  destruct (_ =? 0); apply scan_loop_lens;
    unfold ubsan_halts.Z.DeflateState.set_Len, ubsan_halts.Z.DeflateState.set_Dad; destruct t; cbn
      [ubsan_halts.Z.DeflateState.set_tree_dl ubsan_halts.Z.DeflateState.tree_dl]; unfold
      ubsan_halts.Z.TreeModel.tree_lens in *;
    autorewrite with s5f_dyn_ltree_dl s5f_dyn_dtree_dl s5f_bl_tree_dl; rewrite arr_len_set; exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The last non-zero bit-length code                                     *)
(* ------------------------------------------------------------------------- *)

Lemma bl_order_agree : forall i, 0 <= i -> arr_get ubsan_halts.Z.DeflateState.bl_order_a i = PngModel.Trees.bl_order i.
Proof. intros i Hi. unfold ubsan_halts.Z.DeflateState.bl_order_a, PngModel.Trees.bl_order. rewrite arr_of_list_zlist by
  exact Hi. reflexivity. Qed.

Lemma bl_order_range : forall i, 0 <= i < 19 -> 0 <= PngModel.Trees.bl_order i < 19.
Proof.
  intros i Hi. assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9
                           \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18) by lia.
  assert (Hb : (0 <=? PngModel.Trees.bl_order i) && (PngModel.Trees.bl_order i <? 19) = true)
    by (repeat destruct E as [->|E]; try subst i; vm_compute; reflexivity).
  apply andb_prop in Hb. destruct Hb as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

Lemma bbl_agree : forall f g s (B : PngModel.Trees.Tree) mb,
  (forall i, 0 <= i < 19 -> ubsan_halts.Z.DeflateState.Len s ubsan_halts.Z.DeflateState.TB i = PngModel.Trees.t_len B i)
    ->
  2 <= mb <= 18 -> (Z.to_nat (mb - 2) <= f)%nat -> (Z.to_nat (mb - 2) < g)%nat ->
  ubsan_halts.Z.Trees.build_bl_tree_loop f s mb = PngModel.Trees.bbl_scan g B mb.
Proof.
  induction f as [|f IH]; intros g s B mb HL Hmb Hf Hg.
  - destruct g as [|g]; [lia|]. cbn [ubsan_halts.Z.Trees.build_bl_tree_loop PngModel.Trees.bbl_scan].
    replace mb with 2 by lia. reflexivity.
  - destruct g as [|g]; [lia|]. cbn [ubsan_halts.Z.Trees.build_bl_tree_loop PngModel.Trees.bbl_scan].
    destruct (Z.leb_spec 3 mb) as [H3|H3].
    + replace (mb <? 3) with false by (symmetry; apply Z.ltb_ge; lia).
      rewrite bl_order_agree by lia. rewrite (HL (PngModel.Trees.bl_order mb)) by (apply bl_order_range; lia).
      destruct (negb (PngModel.Trees.t_len B (PngModel.Trees.bl_order mb) =? 0)); [reflexivity|].
      apply IH; [exact HL | lia | lia | lia].
    + replace (mb <? 3) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma s5_bbl_eq : forall s,
  ubsan_halts.Z.Trees.build_bl_tree s =
  (let s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s)
    in
   let s2 := ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
     s1) in
   let s3 := ubsan_halts.Z.Trees.build_tree s2 ubsan_halts.Z.DeflateState.TB in
   let mb := ubsan_halts.Z.Trees.build_bl_tree_loop 17 s3 (ubsan_halts.Z.DeflateState.BL_CODES - 1) in
   (ubsan_halts.Z.DeflateState.set_opt_len s3 (wrap64 (ubsan_halts.Z.DeflateState.ds_opt_len s3 + 3 * (mb + 1) + 5 + 5 +
     4)), mb)).
Proof. reflexivity. Qed.

Lemma rt_bbl_eq : forall ts,
  PngModel.Trees.build_bl_tree ts =
  (let t1 := scan_ts PngModel.Trees.TK_L (PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L) ts in
   let t2 := scan_ts PngModel.Trees.TK_D (PngModel.Trees.ts_maxcode t1 PngModel.Trees.TK_D) t1 in
   let t3 := PngModel.Trees.build_tree PngModel.Trees.TK_BL t2 in
   let mbi := PngModel.Trees.bbl_scan (Z.to_nat PngModel.Trees.BL_CODES + 1) (PngModel.Trees.ts_trees t3
     PngModel.Trees.TK_BL) (PngModel.Trees.BL_CODES - 1) in
   (mbi, PngModel.Trees.set_optlen (PngModel.Trees.u64 (PngModel.Trees.ts_optlen t3 + 3 * (mbi + 1) + 5 + 5 + 4)) t3)).
Proof. reflexivity. Qed.

Lemma scan_ts_trees : forall k mc ts j, j <> k -> j <> PngModel.Trees.TK_BL ->
  PngModel.Trees.ts_trees (scan_ts k mc ts) j = PngModel.Trees.ts_trees ts j.
Proof.
  intros k mc ts j H1 H2. unfold scan_ts. cbn [PngModel.Trees.set_tree PngModel.Trees.set_trees
    PngModel.Trees.ts_trees].
  replace (j =? PngModel.Trees.TK_BL) with false by (symmetry; apply Z.eqb_neq; exact H2).
  replace (j =? k) with false by (symmetry; apply Z.eqb_neq; exact H1). reflexivity.
Qed.

Lemma scan_ts_maxcode : forall k mc ts, PngModel.Trees.ts_maxcode (scan_ts k mc ts) = PngModel.Trees.ts_maxcode ts.
Proof. reflexivity. Qed.

Theorem br_build_bl_tree : forall s ts,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s ->
  scan_ok s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s) ->
    ubsan_halts.Z.DeflateState.ds_l_max_code s < ubsan_halts.Z.DeflateState.L_CODES ->
  scan_ok s ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s) ->
  ubsan_halts.Z.GenBitlenModel.bt_safe (let s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL
    (ubsan_halts.Z.DeflateState.ds_l_max_code s) in
               ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
                 s1)) ubsan_halts.Z.DeflateState.TB ->
  snd (ubsan_halts.Z.Trees.build_bl_tree s) = fst (PngModel.Trees.build_bl_tree ts)
  /\ trel (fst (ubsan_halts.Z.Trees.build_bl_tree s)) (snd (PngModel.Trees.build_bl_tree ts))
  /\ ubsan_halts.Z.TreeModel.tree_lens (fst (ubsan_halts.Z.Trees.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & HdD & _ & _ & _ & _ & _ & EL & ED & _).
  (* scan TL *)
  pose proof (br_scan_tree' s ts ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s) HT HL HsL
    HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s))
    in *.
  set (t1 := scan_ts PngModel.Trees.TK_L (PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L) ts) in *.
  assert (L1 : ubsan_halts.Z.TreeModel.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & HdD1 & _ & _ & _ & _ & _ & _ & ED1 & _).
  assert (ED1s : ubsan_halts.Z.DeflateState.ds_d_max_code s1 = ubsan_halts.Z.DeflateState.ds_d_max_code s).
  { rewrite ED1, ED. subst t1. rewrite scan_ts_maxcode. reflexivity. }
  assert (HsD1 : scan_ok s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s1)).
  { destruct HsD as (Hne & H0 & H1 & H15). rewrite ED1s.
    split; [exact Hne|]. split; [exact H0|]. split; [exact H1|].
    intros i Hi. cbn [ubsan_halts.Z.TreeModel.tsize] in H1. unfold ubsan_halts.Z.DeflateState.Len,
      ubsan_halts.Z.DeflateState.tree_dl in *.
    rewrite (HdD1 i) by (unfold ubsan_halts.Z.DeflateState.D_CODES; lia). subst t1.
    rewrite scan_ts_trees by (unfold PngModel.Trees.TK_D, PngModel.Trees.TK_L, PngModel.Trees.TK_BL; lia).
    rewrite <- (HdD i) by (unfold ubsan_halts.Z.DeflateState.D_CODES; lia). apply H15. exact Hi. }
  (* scan TD *)
  pose proof (br_scan_tree' s1 t1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [ubsan_halts.Z.TreeModel.tsize] in H1; unfold
                  ubsan_halts.Z.DeflateState.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
    s1)) in *.
  set (t2 := scan_ts PngModel.Trees.TK_D (PngModel.Trees.ts_maxcode t1 PngModel.Trees.TK_D) t1) in *.
  assert (L2 : ubsan_halts.Z.TreeModel.tree_lens s2) by (apply scan_tree_lens; exact L1).
  (* build_tree TB *)
  pose proof (br_build_tree s2 t2 ubsan_halts.Z.DeflateState.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 ubsan_halts.Z.DeflateState.TB T2 L2 HS) as L3.
  set (s3 := ubsan_halts.Z.Trees.build_tree s2 ubsan_halts.Z.DeflateState.TB) in *.
  set (t3 := PngModel.Trees.build_tree PngModel.Trees.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : ubsan_halts.Z.Trees.build_bl_tree_loop 17 s3 (ubsan_halts.Z.DeflateState.BL_CODES - 1)
                = PngModel.Trees.bbl_scan (Z.to_nat PngModel.Trees.BL_CODES + 1) (PngModel.Trees.ts_trees t3
                  PngModel.Trees.TK_BL) (PngModel.Trees.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold ubsan_halts.Z.DeflateState.Len, ubsan_halts.Z.DeflateState.tree_dl. apply HbD3. unfold
      ubsan_halts.Z.DeflateState.BL_CODES. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. cbn. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [PngModel.Trees.set_optlen PngModel.Trees.ts_trees PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
      PngModel.Trees.ts_depth PngModel.Trees.ts_maxcode PngModel.Trees.ts_heaplen
         PngModel.Trees.ts_heapmax PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold ubsan_halts.Z.TreeModel.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

(** The same pair with the distance tree's scan condition read after the
    literal tree's scan (the state S5's [tree_phase] describes). *)
Theorem br_build_bl_tree_x3 : forall s ts,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s ->
  scan_ok s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s) ->
    ubsan_halts.Z.DeflateState.ds_l_max_code s < ubsan_halts.Z.DeflateState.L_CODES ->
  (let s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s)
    in scan_ok s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s1)) ->
  ubsan_halts.Z.GenBitlenModel.bt_safe (let s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL
    (ubsan_halts.Z.DeflateState.ds_l_max_code s) in
               ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
                 s1)) ubsan_halts.Z.DeflateState.TB ->
  snd (ubsan_halts.Z.Trees.build_bl_tree s) = fst (PngModel.Trees.build_bl_tree ts)
  /\ trel (fst (ubsan_halts.Z.Trees.build_bl_tree s)) (snd (PngModel.Trees.build_bl_tree ts))
  /\ ubsan_halts.Z.TreeModel.tree_lens (fst (ubsan_halts.Z.Trees.build_bl_tree s)).
Proof.
  intros s ts HT HL HsL HmcL HsD1 HS.
  rewrite s5_bbl_eq, rt_bbl_eq. cbv zeta in HS, HsD1 |- *.
  pose proof HT as HT'. unfold trel in HT'. cbv zeta in HT'.
  destruct HT' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EL & _).
  pose proof (br_scan_tree' s ts ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s) HT HL HsL
    HmcL) as T1.
  cbn [tk_of] in T1. rewrite EL in T1 at 2.
  set (s1 := ubsan_halts.Z.Trees.scan_tree s ubsan_halts.Z.DeflateState.TL (ubsan_halts.Z.DeflateState.ds_l_max_code s))
    in *.
  set (t1 := scan_ts PngModel.Trees.TK_L (PngModel.Trees.ts_maxcode ts PngModel.Trees.TK_L) ts) in *.
  assert (L1 : ubsan_halts.Z.TreeModel.tree_lens s1) by (apply scan_tree_lens; exact HL).
  pose proof T1 as T1'. unfold trel in T1'. cbv zeta in T1'.
  destruct T1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ED1 & _).
  pose proof (br_scan_tree' s1 t1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code s1) T1 L1 HsD1
                ltac:(destruct HsD1 as (_ & _ & H1 & _); cbn [ubsan_halts.Z.TreeModel.tsize] in H1; unfold
                  ubsan_halts.Z.DeflateState.L_CODES; lia)) as T2.
  cbn [tk_of] in T2. rewrite ED1 in T2 at 2.
  set (s2 := ubsan_halts.Z.Trees.scan_tree s1 ubsan_halts.Z.DeflateState.TD (ubsan_halts.Z.DeflateState.ds_d_max_code
    s1)) in *.
  set (t2 := scan_ts PngModel.Trees.TK_D (PngModel.Trees.ts_maxcode t1 PngModel.Trees.TK_D) t1) in *.
  assert (L2 : ubsan_halts.Z.TreeModel.tree_lens s2) by (apply scan_tree_lens; exact L1).
  pose proof (br_build_tree s2 t2 ubsan_halts.Z.DeflateState.TB T2 L2 HS) as T3. cbn [tk_of] in T3.
  pose proof (br_build_tree_lens s2 t2 ubsan_halts.Z.DeflateState.TB T2 L2 HS) as L3.
  set (s3 := ubsan_halts.Z.Trees.build_tree s2 ubsan_halts.Z.DeflateState.TB) in *.
  set (t3 := PngModel.Trees.build_tree PngModel.Trees.TK_BL t2) in *.
  pose proof T3 as T3'. unfold trel in T3'. cbv zeta in T3'.
  destruct T3' as (_ & _ & _ & _ & _ & HbD3 & _ & _ & _ & _ & _ & _ & _ & _ & EOL3 & _).
  assert (EMB : ubsan_halts.Z.Trees.build_bl_tree_loop 17 s3 (ubsan_halts.Z.DeflateState.BL_CODES - 1)
                = PngModel.Trees.bbl_scan (Z.to_nat PngModel.Trees.BL_CODES + 1) (PngModel.Trees.ts_trees t3
                  PngModel.Trees.TK_BL) (PngModel.Trees.BL_CODES - 1)).
  { apply bbl_agree.
    - intros i Hi. unfold ubsan_halts.Z.DeflateState.Len, ubsan_halts.Z.DeflateState.tree_dl. apply HbD3. unfold
      ubsan_halts.Z.DeflateState.BL_CODES. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. cbn. lia.
    - unfold ubsan_halts.Z.DeflateState.BL_CODES, PngModel.Trees.BL_CODES. cbn. lia. }
  rewrite EMB. cbn [fst snd].
  split; [reflexivity|]. split.
  - unfold trel in *. cbv zeta in *. autorewrite with s5f_opt_len.
    cbn [PngModel.Trees.set_optlen PngModel.Trees.ts_trees PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
      PngModel.Trees.ts_depth PngModel.Trees.ts_maxcode PngModel.Trees.ts_heaplen
         PngModel.Trees.ts_heapmax PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches].
    destruct T3 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    repeat (split; [assumption|]). split; [|split; assumption].
    rewrite A15, wrap64_mod. reflexivity.
  - unfold ubsan_halts.Z.TreeModel.tree_lens in *. autorewrite with s5f_opt_len. exact L3.
Qed.

