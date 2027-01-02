(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              B2b (memory level 1): generated copy of live                           with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged. *)
(** * Bridge.DEmit.BrScanTree — pair D29 (first half) of           [scan_tree], S5 vs RT.

    Both write the [0xffff] guard at [tree[max_code + 1]] and then walk the
    code lengths [0 .. max_code] in runs, bumping [bl_tree] frequencies.
    S5's loop keeps its state as [set_bl_tree_fc s1 b] ([ScanModel]); RT's
    carries the [bl_tree] alone.  [scan_loop_rel] relates the two loops by
    induction on S5's fuel.

    The DTreeIface statement [br_scan_tree] needs one hypothesis more than
    [scan_ok]: [max_code < L_CODES].  RT's loop has fuel [L_CODES + 3] while
    [scan_ok] admits a literal tree's [max_code] up to 571; [scan_cex] below
    is a related pair, [scan_ok] at [max_code = 400], where the two
    [bl_tree] frequencies of [REP_3_6] come out 67 (S5) and 48 (RT).  At
    every real call [max_code < elems <= L_CODES] ([build_tree]'s result). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees
  ubsan_halts.Z.TreeModel ubsan_halts.Z.ScanModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees
  Core.Spec.PngModel.ZBitsOut.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsLB
  Core.Bridge.DEmit.DTreeDefsLB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(* ------------------------------------------------------------------------- *)
(* 1.  One run's bl_tree update                                              *)
(* ------------------------------------------------------------------------- *)

Lemma tsf_fc : forall t i v, PngModel.Trees.tr_fc (PngModel.Trees.t_setfreq t i v) = Base.zset (PngModel.Trees.tr_fc t)
  i (Base.u16 v).
Proof. reflexivity. Qed.
Lemma tsf_dl : forall t i v, PngModel.Trees.tr_dl (PngModel.Trees.t_setfreq t i v) = PngModel.Trees.tr_dl t.
Proof. reflexivity. Qed.

(** RT's update, verbatim from [scan_go]. *)
Definition rt_upd (mn : Z) (bl : PngModel.Trees.Tree) (curlen prevlen count : Z) : PngModel.Trees.Tree :=
  if Z.ltb count mn then PngModel.Trees.t_setfreq bl curlen (PngModel.Trees.t_freq bl curlen + count)
  else if negb (Z.eqb curlen 0) then
    let b1 := if negb (Z.eqb curlen prevlen)
              then PngModel.Trees.t_setfreq bl curlen (PngModel.Trees.t_freq bl curlen + 1) else bl in
    PngModel.Trees.t_setfreq b1 PngModel.Trees.REP_3_6 (PngModel.Trees.t_freq b1 PngModel.Trees.REP_3_6 + 1)
  else if Z.leb count 10 then PngModel.Trees.t_setfreq bl PngModel.Trees.REPZ_3_10 (PngModel.Trees.t_freq bl
    PngModel.Trees.REPZ_3_10 + 1)
  else PngModel.Trees.t_setfreq bl PngModel.Trees.REPZ_11_138 (PngModel.Trees.t_freq bl PngModel.Trees.REPZ_11_138 + 1).

Lemma bumpd_rel : forall (b : arr) (bl : PngModel.Trees.Tree) i d,
  arr_rel b (PngModel.Trees.tr_fc bl) 0 39 -> arr_len b = 39 -> 0 <= i < 39 ->
  arr_rel (arr_set b i (wrap16 (arr_get b i + d))) (PngModel.Trees.tr_fc (PngModel.Trees.t_setfreq bl i
    (PngModel.Trees.t_freq bl i + d))) 0 39
  /\ PngModel.Trees.tr_dl (PngModel.Trees.t_setfreq bl i (PngModel.Trees.t_freq bl i + d)) = PngModel.Trees.tr_dl bl
  /\ arr_len (arr_set b i (wrap16 (arr_get b i + d))) = 39.
Proof.
  intros b bl i d H Hl Hi. rewrite tsf_fc, tsf_dl, arr_len_set. split; [|split; [reflexivity | exact Hl]].
  unfold PngModel.Trees.t_freq. rewrite <- (H i Hi), <- wrap16_u16. apply arr_rel_set; [exact H | lia].
Qed.

Lemma st_upd_rel : forall mn b bl c p k,
  arr_rel b (PngModel.Trees.tr_fc bl) 0 39 -> arr_len b = 39 -> 0 <= c <= 15 ->
  arr_rel (ubsan_halts.Z.ScanModel.st_upd mn b c p k) (PngModel.Trees.tr_fc (rt_upd mn bl c p k)) 0 39
  /\ PngModel.Trees.tr_dl (rt_upd mn bl c p k) = PngModel.Trees.tr_dl bl
  /\ arr_len (ubsan_halts.Z.ScanModel.st_upd mn b c p k) = 39.
Proof.
  intros mn b bl c p k H Hl Hc. unfold ubsan_halts.Z.ScanModel.st_upd, rt_upd.
  destruct (k <? mn); [apply bumpd_rel; auto; lia|].
  destruct (negb (c =? 0)).
  - cbv zeta. destruct (negb (c =? p)).
    + destruct (bumpd_rel b bl c 1 H Hl ltac:(lia)) as (H1 & D1 & L1).
      destruct (bumpd_rel _ _ PngModel.Trees.REP_3_6 1 H1 L1 ltac:(unfold PngModel.Trees.REP_3_6; lia)) as (H2 & D2 &
        L2).
      unfold ubsan_halts.Z.DeflateState.REP_3_6. change PngModel.Trees.REP_3_6 with 16 in *.
      split; [exact H2|]. split; [rewrite D2; exact D1 | exact L2].
    + apply bumpd_rel; auto. unfold ubsan_halts.Z.DeflateState.REP_3_6; lia.
  - destruct (k <=? 10); apply bumpd_rel; auto; [unfold ubsan_halts.Z.DeflateState.REPZ_3_10 | unfold
    ubsan_halts.Z.DeflateState.REPZ_11_138]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The loops                                                             *)
(* ------------------------------------------------------------------------- *)

Section Loop.
Variable t : ubsan_halts.Z.DeflateState.tree_id.
Variable s1 : ubsan_halts.Z.DeflateState.deflate_state.
Variable tg : PngModel.Trees.Tree.
Variable mc : Z.
Hypothesis Hag : forall i, 0 <= i <= mc + 1 -> ubsan_halts.Z.DeflateState.Len s1 t i = PngModel.Trees.t_len tg i.
Hypothesis H15 : forall i, 0 <= i <= mc -> 0 <= ubsan_halts.Z.DeflateState.Len s1 t i <= 15.

Lemma scan_loop_rel : forall f g n p q c mx mn b bl,
  n + Z.of_nat f = mc + 1 -> (f < g)%nat -> 0 <= n -> q = ubsan_halts.Z.DeflateState.Len s1 t n ->
  arr_rel b (PngModel.Trees.tr_fc bl) 0 39 -> arr_len b = 39 ->
  exists b', ubsan_halts.Z.Trees.scan_tree_loop f (ubsan_halts.Z.DeflateState.set_bl_tree_fc s1 b) t mc n p q c mx mn =
    ubsan_halts.Z.DeflateState.set_bl_tree_fc s1 b'
    /\ arr_rel b' (PngModel.Trees.tr_fc (PngModel.Trees.scan_go g tg mc n p q c mx mn bl)) 0 39
    /\ PngModel.Trees.tr_dl (PngModel.Trees.scan_go g tg mc n p q c mx mn bl) = PngModel.Trees.tr_dl bl
    /\ arr_len b' = 39.
Proof using t s1 tg mc Hag H15.
  induction f as [|f IH]; intros g n p q c mx mn b bl Hnf Hfg Hn Hq Hb Hl.
  - destruct g as [|g]; [lia|]. rewrite ubsan_halts.Z.ScanModel.scan_loop_0. cbn [PngModel.Trees.scan_go].
    replace (mc <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    exists b. split; [reflexivity|]. split; [exact Hb|]. split; [reflexivity | exact Hl].
  - destruct g as [|g]; [lia|]. rewrite ubsan_halts.Z.ScanModel.scan_loop_S. cbn [PngModel.Trees.scan_go].
    replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia).
    replace (mc <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    cbv zeta. rewrite (Hag (n + 1)) by lia.
    destruct ((c + 1 <? mx) && (q =? PngModel.Trees.t_len tg (n + 1))).
    + apply IH; try assumption; try lia. rewrite (Hag (n + 1)) by lia. reflexivity.
    + assert (Hq15 : 0 <= q <= 15) by (rewrite Hq; apply H15; lia).
      destruct (st_upd_rel mn b bl q p (c + 1) Hb Hl Hq15) as (U1 & U2 & U3).
      assert (Hq' : PngModel.Trees.t_len tg (n + 1) = ubsan_halts.Z.DeflateState.Len s1 t (n + 1)) by (rewrite (Hag (n +
        1)) by lia; reflexivity).
      unfold ubsan_halts.Z.Trees.tree_counts.
      destruct (PngModel.Trees.t_len tg (n + 1) =? 0); [|destruct (q =? PngModel.Trees.t_len tg (n + 1))].
      * destruct (IH g (n + 1) q (PngModel.Trees.t_len tg (n + 1)) 0 138 3 _ _ ltac:(lia) ltac:(lia) ltac:(lia) Hq' U1
        U3)
          as (b' & E & R & D & L).
        exists b'. split; [exact E|]. split; [exact R|]. split; [exact (eq_trans D U2) | exact L].
      * destruct (IH g (n + 1) q (PngModel.Trees.t_len tg (n + 1)) 0 6 3 _ _ ltac:(lia) ltac:(lia) ltac:(lia) Hq' U1 U3)
          as (b' & E & R & D & L).
        exists b'. split; [exact E|]. split; [exact R|]. split; [exact (eq_trans D U2) | exact L].
      * destruct (IH g (n + 1) q (PngModel.Trees.t_len tg (n + 1)) 0 7 4 _ _ ltac:(lia) ltac:(lia) ltac:(lia) Hq' U1 U3)
          as (b' & E & R & D & L).
        exists b'. split; [exact E|]. split; [exact R|]. split; [exact (eq_trans D U2) | exact L].
Qed.

End Loop.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma tsl_dl : forall tr i v, PngModel.Trees.tr_dl (PngModel.Trees.t_setlen tr i v) = Base.zset (PngModel.Trees.tr_dl
  tr) i (Base.u16 v).
Proof. reflexivity. Qed.
Lemma tsl_fc : forall tr i v, PngModel.Trees.tr_fc (PngModel.Trees.t_setlen tr i v) = PngModel.Trees.tr_fc tr.
Proof. reflexivity. Qed.

Lemma set_tree_get : forall k tr ts j,
  PngModel.Trees.ts_trees (PngModel.Trees.set_tree k tr ts) j = if Z.eqb j k then tr else PngModel.Trees.ts_trees ts j.
Proof. reflexivity. Qed.

Ltac rt_frame :=
  cbn [PngModel.Trees.ts_maxcode PngModel.Trees.ts_blcount PngModel.Trees.ts_heap PngModel.Trees.ts_heaplen
    PngModel.Trees.ts_heapmax PngModel.Trees.ts_depth
       PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches PngModel.Trees.set_tree
         PngModel.Trees.set_trees].

Theorem br_scan_tree' : forall s ts t mc,
  trel s ts -> ubsan_halts.Z.TreeModel.tree_lens s -> scan_ok s t mc -> mc < ubsan_halts.Z.DeflateState.L_CODES ->
  trel (ubsan_halts.Z.Trees.scan_tree s t mc) (scan_ts (tk_of t) mc ts).
Proof.
  intros s ts t mc H Hl (Htb & Hmc0 & Hmc1 & H15) HmcL.
  set (T := PngModel.Trees.ts_trees ts (tk_of t)).
  set (B := PngModel.Trees.ts_trees ts PngModel.Trees.TK_BL).
  set (tg := PngModel.Trees.t_setlen T (mc + 1) 65535).
  set (s1 := ubsan_halts.Z.DeflateState.set_Len s t (mc + 1) 65535).
  destruct H as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15 & T16 & T17).
  destruct Hl as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
  assert (Hdl : arr_len (ubsan_halts.Z.DeflateState.tree_dl s t) = ubsan_halts.Z.TreeModel.tsize t) by (destruct t; cbn;
    assumption).
  assert (HlenT : forall i, 0 <= i < ubsan_halts.Z.TreeModel.tsize t -> ubsan_halts.Z.DeflateState.Len s t i =
    PngModel.Trees.t_len T i).
  { intros i Hi. subst T. unfold ubsan_halts.Z.DeflateState.Len, PngModel.Trees.t_len. destruct t; cbn
    [ubsan_halts.Z.DeflateState.tree_dl tk_of ubsan_halts.Z.TreeModel.tsize] in *;
      [apply T2 | apply T4 | congruence]; unfold ubsan_halts.Z.DeflateState.HEAP_SIZE,
        ubsan_halts.Z.DeflateState.D_CODES; lia. }
  assert (Hag : forall i, 0 <= i <= mc + 1 -> ubsan_halts.Z.DeflateState.Len s1 t i = PngModel.Trees.t_len tg i).
  { intros i Hi. subst s1 tg. rewrite ubsan_halts.Z.ScanModel.Len_set_Len by lia. unfold PngModel.Trees.t_len. rewrite
    tsl_dl. unfold Base.zset.
    destruct (Z.eqb_spec (mc + 1) i) as [E|E].
    - subst i. rewrite Z.eqb_refl, wrap16_u16. reflexivity.
    - replace (i =? mc + 1) with false by (symmetry; apply Z.eqb_neq; lia). apply HlenT. lia. }
  assert (H15' : forall i, 0 <= i <= mc -> 0 <= ubsan_halts.Z.DeflateState.Len s1 t i <= 15).
  { intros i Hi. subst s1. rewrite ubsan_halts.Z.ScanModel.Len_set_Len by lia.
    replace (mc + 1 =? i) with false by (symmetry; apply Z.eqb_neq; lia). apply H15. exact Hi. }
  assert (HL0 : ubsan_halts.Z.DeflateState.Len s t 0 = ubsan_halts.Z.DeflateState.Len s1 t 0).
  { subst s1. rewrite ubsan_halts.Z.ScanModel.Len_set_Len by lia. replace (mc + 1 =? 0) with false by (symmetry; apply
    Z.eqb_neq; lia).
    reflexivity. }
  assert (HL0' : ubsan_halts.Z.DeflateState.Len s t 0 = PngModel.Trees.t_len T 0) by (apply HlenT; destruct t; cbn
    [ubsan_halts.Z.TreeModel.tsize]; lia).
  assert (HB : arr_rel (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s1) (PngModel.Trees.tr_fc B) 0 39).
  { subst s1. destruct t; [| | congruence]; unfold ubsan_halts.Z.DeflateState.set_Len,
    ubsan_halts.Z.DeflateState.set_Dad; cbn [ubsan_halts.Z.DeflateState.set_tree_dl ubsan_halts.Z.DeflateState.tree_dl];
      autorewrite with s5f_dyn_ltree_dl s5f_dyn_dtree_dl; exact T5. }
  assert (HBl : arr_len (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s1) = 39).
  { subst s1. destruct t; [| | congruence]; unfold ubsan_halts.Z.DeflateState.set_Len,
    ubsan_halts.Z.DeflateState.set_Dad; cbn [ubsan_halts.Z.DeflateState.set_tree_dl ubsan_halts.Z.DeflateState.tree_dl];
      autorewrite with s5f_dyn_ltree_dl s5f_dyn_dtree_dl; exact L5. }
  destruct (scan_loop_rel t s1 tg mc Hag H15' (Z.to_nat (mc + 1)) (Z.to_nat PngModel.Trees.L_CODES + 3) 0 (-1)
              (ubsan_halts.Z.DeflateState.Len s t 0) 0 (if ubsan_halts.Z.DeflateState.Len s t 0 =? 0 then 138 else 7)
                (if ubsan_halts.Z.DeflateState.Len s t 0 =? 0 then 3 else 4)
              (ubsan_halts.Z.DeflateState.ds_bl_tree_fc s1) B ltac:(lia) ltac:(unfold PngModel.Trees.L_CODES,
                ubsan_halts.Z.DeflateState.L_CODES in *; lia) ltac:(lia)
              HL0 HB HBl) as (b' & E & R & D & Lb).
  assert (ES : ubsan_halts.Z.Trees.scan_tree s t mc = ubsan_halts.Z.DeflateState.set_bl_tree_fc s1 b').
  { unfold ubsan_halts.Z.Trees.scan_tree. cbv zeta. fold s1. rewrite <- E, ubsan_halts.Z.ScanModel.sbf_self.
    destruct (ubsan_halts.Z.DeflateState.Len s t 0 =? 0); reflexivity. }
  assert (ER : scan_ts (tk_of t) mc ts
               = PngModel.Trees.set_tree PngModel.Trees.TK_BL (PngModel.Trees.scan_go (Z.to_nat PngModel.Trees.L_CODES +
                 3) tg mc 0 (-1) (ubsan_halts.Z.DeflateState.Len s t 0) 0
                    (if ubsan_halts.Z.DeflateState.Len s t 0 =? 0 then 138 else 7) (if ubsan_halts.Z.DeflateState.Len s
                      t 0 =? 0 then 3 else 4) B)
                  (PngModel.Trees.set_tree (tk_of t) tg ts)).
  { unfold scan_ts, PngModel.Trees.scan_tree. fold T B tg. rewrite HL0'. reflexivity. }
  rewrite ES, ER. clear ES ER E.
  set (bl' := PngModel.Trees.scan_go _ tg mc 0 (-1) (ubsan_halts.Z.DeflateState.Len s t 0) 0 _ _ B) in *.
  unfold trel. cbv zeta. rewrite !set_tree_get. rt_frame.
  subst s1. destruct t; [| | congruence]; cbn [tk_of] in *;
    unfold ubsan_halts.Z.DeflateState.set_Len, ubsan_halts.Z.DeflateState.set_Dad in *; cbn
      [ubsan_halts.Z.DeflateState.set_tree_dl ubsan_halts.Z.DeflateState.tree_dl] in *;
    autorewrite with s5f_bl_tree_fc s5f_dyn_ltree_dl s5f_dyn_dtree_dl;
    cbn [Z.eqb PngModel.Trees.TK_L PngModel.Trees.TK_D PngModel.Trees.TK_BL Pos.eqb];
    subst tg T; rewrite ?tsl_dl, ?tsl_fc, ?D.
  - split; [exact T1|]. split.
    + rewrite <- wrap16_u16. apply arr_rel_set; [exact T2 | unfold ubsan_halts.Z.DeflateState.HEAP_SIZE,
      ubsan_halts.Z.TreeModel.tsize in *; lia].
    + exact (conj T3 (conj T4 (conj R (conj T6 (conj T7 (conj T8 (conj T9 (conj T10 (conj T11 (conj T12
               (conj T13 (conj T14 (conj T15 (conj T16 T17)))))))))))))).
  - split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split.
    + rewrite <- wrap16_u16. apply arr_rel_set; [exact T4 | unfold ubsan_halts.Z.DeflateState.D_CODES,
      ubsan_halts.Z.TreeModel.tsize in *; lia].
    + split; [exact R|]. repeat (split; [assumption|]). assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Why [max_code < L_CODES] is needed                                    *)
(* ------------------------------------------------------------------------- *)

Definition cex_s0 : ubsan_halts.Z.DeflateState.deflate_state :=
  ubsan_halts.Z.DeflateState.ds_of_oracle (fun _ => 0) 0%N (ubsan_halts.Z.DeflateState.cstrm_of_call (mkZCall [] 0
    zstrm0)).
Fixpoint cex_setlens (n : nat) (s : ubsan_halts.Z.DeflateState.deflate_state) : ubsan_halts.Z.DeflateState.deflate_state
  :=
  match n with O => s | S k => cex_setlens k (ubsan_halts.Z.DeflateState.set_Len s ubsan_halts.Z.DeflateState.TL
    (Z.of_nat k) 1) end.
Fixpoint cex_rsetlens (n : nat) (t : PngModel.Trees.Tree) : PngModel.Trees.Tree :=
  match n with O => t | S k => cex_rsetlens k (PngModel.Trees.t_setlen t (Z.of_nat k) 1) end.
Definition cex_s := cex_setlens 401 cex_s0.
Definition cex_ts := PngModel.Trees.set_tree PngModel.Trees.TK_L (cex_rsetlens 401 (PngModel.Trees.ts_trees
  PngModel.Trees.ts_new PngModel.Trees.TK_L)) PngModel.Trees.ts_new.

(** [cex_s]/[cex_ts]: every tree array zero except literal code lengths
    0..400 = 1 on both sides (so [trel] holds, checked entrywise by
    [arr_relb]), and [scan_ok cex_s TL 400] holds ([401 < 573], lengths 1).
    The scans disagree on [bl_tree[REP_3_6]]. *)
Example scan_cex :
  arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_ltree_dl cex_s) (PngModel.Trees.tr_dl (PngModel.Trees.ts_trees cex_ts
    PngModel.Trees.TK_L)) 0 573 = true
  /\ arr_relb (ubsan_halts.Z.DeflateState.ds_dyn_ltree_fc cex_s) (PngModel.Trees.tr_fc (PngModel.Trees.ts_trees cex_ts
    PngModel.Trees.TK_L)) 0 573 = true
  /\ arr_relb (ubsan_halts.Z.DeflateState.ds_bl_tree_fc cex_s) (PngModel.Trees.tr_fc (PngModel.Trees.ts_trees cex_ts
    PngModel.Trees.TK_BL)) 0 39 = true
  /\ (ubsan_halts.Z.DeflateState.Len cex_s ubsan_halts.Z.DeflateState.TL 400, ubsan_halts.Z.DeflateState.Len cex_s
    ubsan_halts.Z.DeflateState.TL 401) = (1, 0)
  /\ (arr_get (ubsan_halts.Z.DeflateState.ds_bl_tree_fc (ubsan_halts.Z.Trees.scan_tree cex_s
    ubsan_halts.Z.DeflateState.TL 400)) 16,
      PngModel.Trees.tr_fc (PngModel.Trees.ts_trees (scan_ts PngModel.Trees.TK_L 400 cex_ts) PngModel.Trees.TK_BL) 16) =
        (67, 48).
Proof. vm_compute. repeat split; reflexivity. Qed.

