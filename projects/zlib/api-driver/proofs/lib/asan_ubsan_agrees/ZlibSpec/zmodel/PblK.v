(*         (PBL, the K bound and P2; proposed to the          ): scan_tree's blocks count only their own length or the
   repeat codes 16 / 17 / 18 (ScanModel.st_upd), and every length is at most the level's depth (PblDepth), so the bl
   symbols above the depth are never counted: 10 .. 15 at LS = 128, 12 .. 15 at LS = 256 (PBL_KB,        's KB).
   Then bl symbol 15 (bl_order's last) is not a leaf of the bl tree, its length is 0, and HCLEN <= 18 (P2_obl). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees HuffTree HuffBuild HuffFib
     HuffSpec HuffFlush HuffSend DeflRoom OverlayFBS OverlayRace OverlayFlush OverlayDyn OverlayHdr OverlayNeed PblShare
     PblDepth PblHdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel BuildTreeModel ScanModel SendModel
     CompressModel GenBitlenModel.
Import ListNotations.
Local Open Scope Z_scope.

(** the K bound: no bl symbol above the level's depth is counted after the two scans *)
Definition PBL_KB : Prop := forall syms s buf len last fY1 fY2 fY3 fY4 fY5,
  NEED_PRE syms s buf len last fY1 fY2 fY3 fY4 fY5 -> (LS s = 128 \/ LS s = 256) ->
  forall y, pbl_hd (LS s) < y <= 15 -> arr_get (ds_bl_tree_fc fY4) y = 0.

Lemma st_upd_other11 : forall mn b cu pr ct y, 0 <= y <= 15 -> y <> cu ->
  arr_get (st_upd mn b cu pr ct) y = arr_get b y.
Proof.
  intros mn b cu pr ct y Hy Hne. unfold st_upd, REP_3_6, REPZ_3_10, REPZ_11_138. cbv zeta.
  destruct (ct <? mn); cbv iota; [rewrite arr_get_set_other by lia; reflexivity|].
  destruct (negb (cu =? 0)); cbv iota.
  - rewrite arr_get_set_other by lia. destruct (negb (cu =? pr)); cbv iota; [rewrite arr_get_set_other by lia|]; reflexivity.
  - destruct (ct <=? 10); cbv iota; rewrite arr_get_set_other by lia; reflexivity.
Qed.

Lemma fold_other11 : forall E b y, 0 <= y <= 15 ->
  Forall (fun e => let '(mn0, cu, pr, ct) := e in cu <> y) E ->
  arr_get (fold_left em_upd E b) y = arr_get b y.
Proof.
  induction E as [|[[[mn0 cu] pr] ct] E IH]; intros b y Hy F; cbn [fold_left]; [reflexivity|].
  apply Forall_cons_iff in F. destruct F as (F1 & F). cbv beta iota in F1.
  change (em_upd b (mn0, cu, pr, ct)) with (st_upd mn0 b cu pr ct).
  rewrite (IH _ y Hy F). apply st_upd_other11; lia.
Qed.

(** every block emits a length the tree has on 0 .. mc *)
Lemma emits_cu11 : forall (P : Z -> Prop) f lens mc n p q c mx mn,
  (forall i, 0 <= i <= mc -> P (lens i)) -> (n <= mc -> q = lens n) -> 0 <= n ->
  Forall (fun e => let '(mn0, cu, pr, ct) := e in P cu) (emits f lens mc n p q c mx mn).
Proof.
  intros P. induction f as [|f IH]; intros lens mc n p q c mx mn HP Hq Hn; cbn [emits]; [constructor|].
  destruct (Z.leb_spec n mc); [|constructor]. cbv zeta. specialize (Hq ltac:(lia)).
  destruct ((c + 1 <? mx) && (q =? lens (n + 1))).
  - apply IH; auto; lia.
  - destruct (tree_counts q (lens (n + 1))) as [mx' mn'].
    constructor; [cbv beta iota; subst q; apply HP; lia| apply IH; auto; lia].
Qed.

(** one scan leaves the counts above the depth unchanged *)
Lemma kb_scan11 : forall s0 t mc (L5 : Z -> Z) H b y,
  (forall i, 0 <= i <= mc + 1 -> L5 i = Len (set_Len s0 t (mc + 1) 65535) t i) ->
  (forall i, 0 <= i <= mc -> 0 <= L5 i <= H) -> 0 <= H -> H < y <= 15 ->
  arr_get (fold_left em_upd (scan_E s0 t mc) b) y = arr_get b y.
Proof.
  intros s0 t mc L5 H b y LQ LH H0 Hy. apply fold_other11; [lia|].
  unfold scan_E. cbv zeta. apply (emits_cu11 (fun v => v <> y)); [| intros _; reflexivity| lia].
  intros i Hi. cbv beta. rewrite <- LQ by lia. pose proof (LH i Hi). lia.
Qed.

Theorem pbl_kb : PBL_KB.
Proof.
  intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2 y Hy.
  pose proof (pbl_depth syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2) as (DL & DD).
  destruct NP as (FB & EfY1 & EfY2 & EfY3 & EfY4 & EfY5).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5
              (set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)))
              EfY1 EfY2 EfY3 EfY4 EfY5 eq_refl)
    as (LL & LzL & LD' & LzD & LB & LzB & b4 & FF).
  pose proof (@ff_RL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RL.
  pose proof (@ff_RD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as RD.
  pose proof (@ff_EY3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY3.
  pose proof (@ff_EY4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as EY4.
  pose proof (@ff_LQ2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ2.
  pose proof (@ff_LQ3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as LQ3.
  pose proof (@ff_BL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as BL2.
  pose proof (@ff_B0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as B0.
  pose proof (@ff_TL2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL2.
  pose proof (@ff_TL3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as TL3.
  assert (HD : 9 <= pbl_hd (LS s) <= 11) by (unfold pbl_hd; destruct (LS s =? 128); lia).
  assert (AL2 : bt_mc s TL + 1 < arr_len (tree_dl fY2 TL)).
  { unfold tree_lens in TL2. destruct TL2 as (_ & X & _). change (tree_dl fY2 TL) with (ds_dyn_ltree_dl fY2). lia. }
  assert (AL3 : bt_mc s TD + 1 < arr_len (tree_dl fY3 TD)).
  { unfold tree_lens in TL3. destruct TL3 as (_ & _ & _ & X & _). change (tree_dl fY3 TD) with (ds_dyn_dtree_dl fY3). lia. }
  assert (E3 : ds_bl_tree_fc fY3 = fold_left em_upd (scan_E fY2 TL (bt_mc s TL)) (ds_bl_tree_fc fY2)).
  { rewrite EY3, (scan_fold11 fY2 TL (bt_mc s TL) ltac:(lia) AL2). reflexivity. }
  assert (E4 : ds_bl_tree_fc fY4 = fold_left em_upd (scan_E fY3 TD (bt_mc s TD)) (ds_bl_tree_fc fY3)).
  { rewrite EY4, (scan_fold11 fY3 TD (bt_mc s TD) ltac:(lia) AL3). reflexivity. }
  rewrite E4, (kb_scan11 fY3 TD (bt_mc s TD) (Len fY5 TD) (pbl_hd (LS s)) _ y LQ3 DD ltac:(lia) Hy).
  rewrite E3, (kb_scan11 fY2 TL (bt_mc s TL) (Len fY5 TL) (pbl_hd (LS s)) _ y LQ2 DL ltac:(lia) Hy).
  rewrite BL2. apply B0. lia.
Qed.

Lemma bbl_le11 : forall f s m, build_bl_tree_loop f s m <= m.
Proof.
  induction f as [|f IH]; intros s m; cbn [build_bl_tree_loop]; [lia|].
  destruct (Z.leb 3 m); [| lia]. destruct (negb (Z.eqb (Len s TB (arr_get bl_order_a m)) 0)); [lia|].
  specialize (IH s (m - 1)). lia.
Qed.

Lemma bbl_step11 : forall f s m, 3 <= m -> Len s TB (arr_get bl_order_a m) = 0 ->
  build_bl_tree_loop (S f) s m = build_bl_tree_loop f s (m - 1).
Proof.
  intros f s m H3 HL. cbn [build_bl_tree_loop]. rewrite HL.
  destruct (Z.leb_spec 3 m); [| lia]. reflexivity.
Qed.

(** P2 (lane C's, absorbed): HCLEN <= 18 at LS = 128 / 256 *)
Theorem P2_ok : P2_obl.
Proof.
  unfold P2_obl. intros syms s buf len last fY1 fY2 fY3 fY4 fY5 NP. unfold P2_hclen. intros LS2.
  assert (HD : pbl_hd (LS s) <= 11) by (unfold pbl_hd; destruct (LS s =? 128); lia).
  pose proof (pbl_kb syms s buf len last fY1 fY2 fY3 fY4 fY5 NP LS2 15 ltac:(lia)) as K15.
  destruct NP as (FB & EfY1 & EfY2 & EfY3 & EfY4 & EfY5).
  destruct (flush_facts syms s buf len last FB fY1 fY2 fY3 fY4 fY5
              (set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)))
              EfY1 EfY2 EfY3 EfY4 EfY5 eq_refl)
    as (LL & LzL & LD' & LzD & LB & LzB & b4 & FF).
  pose proof (@ff_ZB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FF) as ZB.
  assert (NI : ~ In 15 (bt_U fY4 TB)).
  { intros I. unfold bt_U, UP in I. apply in_app_or in I. destruct I as [I|I].
    - unfold Ulist in I. apply Ul_in in I; [| unfold sd_elems, BL_CODES; lia]. apply (proj2 I). exact K15.
    - destruct (pads_small TB (tree_fc fY4 TB)) as (_ & PS). destruct (PS 15 I) as (J2 & _). lia. }
  destruct (ZB 15 ltac:(lia) NI) as (L15 & _).
  assert (BO : arr_get bl_order_a 18 = 15) by (vm_compute; reflexivity).
  unfold fmb. rewrite (bbl_step11 16 fY5 18 ltac:(lia) ltac:(rewrite BO; exact L15)).
  pose proof (bbl_le11 16 fY5 (18 - 1)). lia.
Qed.

(** P7 with P2 and P4 discharged: dyn_need's conclusion at LS = 128 / 256 from lane A's P3 alone *)
Theorem P7_ok3 : P3_obl ->
  forall syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh,
  FBS syms s buf len last ->
  fY1 = build_tree (fs0 s) TL -> fY2 = build_tree fY1 TD -> fY3 = scan_tree fY2 TL (ds_l_max_code fY2) ->
  fY4 = scan_tree fY3 TD (ds_d_max_code fY3) -> fY5 = build_tree fY4 TB ->
  fY6 = set_opt_len fY5 (wrap64 (ds_opt_len fY5 + 3 * (fmb fY5 + 1) + 5 + 5 + 4)) ->
  fX7 = send_bits fY6 (Z.shiftl DYN_TREES 1 + last) 3 ->
  fXh = send_all_trees fX7 (ds_l_max_code fX7 + 1) (ds_d_max_code fX7 + 1) (fmb fY5 + 1) ->
  P7_need syms s fY6 fXh.
Proof. intros H3. exact (P7_ok4 P2_ok H3). Qed.

(** OverlayNeed.dyn_need at LS = 128 / 256, open only on lane A's P3 *)
Theorem dyn_need_pbl : P3_obl -> forall syms s buf len last, FBS syms s buf len last -> (LS s = 128 \/ LS s = 256) ->
  dyn_need syms s last.
Proof.
  intros H3 syms s buf len last FB LS2. unfold dyn_need.
  intros fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh E1 E2 E3 E4 E5 E6 E7 Eh OPT.
  exact (P7_ok3 H3 syms s buf len last fY1 fY2 fY3 fY4 fY5 fY6 fX7 fXh FB E1 E2 E3 E4 E5 E6 E7 Eh LS2 OPT).
Qed.
