(** * J2M3.M3PkHR — deflateParams inside the huff / rle classes (            , 2026-11-03; plan
                                item 3, "params_set mid-block within a class")

    Off level 0 with no hash change, [params_set] is a re-configuration: only [d_cfg] moves ([ps_lz]), and the
    geometry moves only through [dg_frame].  deflate_huff / deflate_rle read neither the level's four numbers nor
    the function, so        's class states [HSt] / [RSt] (M2HRWalkH / M2HRWalkR) are kept by ANY [params_set] to a
    compressing level at the class's own strategy, mid-block or not: [m2_open_h_params], [m2_open_r_params].
    DsInv at the class's views re-frames through g-residue's [dsinv_set_level] / [dsinv_set_strategy]
    ([dsinv_params_lz_view]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm DhPre DrFill DrPre J2M1.M1Session J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv M2HRFill M2HRWalkH
  M2HRWalkR M2KitHR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd M3BndK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsInv RtParamsFacts.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. DsInv at any LSt view, across params_set off level 0                  *)
(* ========================================================================== *)

Lemma dsinv_params_lz_view : forall wrap slid Ins toks t lv sg l,
  dg_level (d_cfg t) <> 0 ->
  DsInv (d_cfg t) wrap slid Ins toks (setD_ls l t) ->
  DsInv (d_cfg (params_set lv sg t)) wrap slid Ins toks (setD_ls l (params_set lv sg t)).
Proof.
  intros wrap slid Ins toks t lv sg l L0 H.
  destruct t as [c st lf w ts ls sm]. cbn [d_cfg] in L0, H.
  unfold params_set. cbv zeta. cbn [d_cfg d_ts].
  replace ((dg_level c =? 0) && negb (ts_matches ts =? 0)) with false
    by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; exact L0).
  cbn [setD_ls] in H.
  destruct (negb (dg_level c =? lv)); cbn [d_cfg setD_cfg setD_ls].
  - pose proof (dsinv_set_strategy _ _ _ _ _ _ sg (dsinv_set_level _ _ _ _ _ _ lv H)) as R.
    cbn [setD_cfg d_cfg] in R. exact R.
  - pose proof (dsinv_set_strategy _ _ _ _ _ _ sg H) as R. cbn [setD_cfg] in R. exact R.
Qed.

Lemma ls_params_lz : forall lv sg t, dg_level (d_cfg t) <> 0 -> d_ls (params_set lv sg t) = d_ls t.
Proof. intros lv sg t L0. rewrite (ps_lz lv sg t L0). destruct t; reflexivity. Qed.

Lemma ls_setls : forall l t, d_ls (setD_ls l t) = l.
Proof. intros l []. reflexivity. Qed.

Lemma setD_ls_twice : forall a b t, setD_ls a (setD_ls b t) = setD_ls a t.
Proof. intros a b []. reflexivity. Qed.

(* ========================================================================== *)
(** ** 2. The parked forms and the class states                                 *)
(* ========================================================================== *)

Lemma dsinvhp_params_lz : forall wrap slid Ins toks t lv sg,
  dg_level (d_cfg t) <> 0 ->
  DsInvHP (d_cfg t) wrap slid Ins toks t ->
  DsInvHP (d_cfg (params_set lv sg t)) wrap slid Ins toks (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg L0 [[h D] P].
  split; [|exact (pend_ok_params Ins t lv sg P)].
  exists h. unfold ins_view in D |- *.
  rewrite ls_setls in D. rewrite setD_ls_twice in D.
  rewrite ls_setls. rewrite setD_ls_twice.
  rewrite (ls_params_lz lv sg t L0).
  exact (dsinv_params_lz_view _ _ _ _ t lv sg _ L0 D).
Qed.

Lemma dsinvrp_params_lz : forall wrap slid Ins toks t lv sg,
  dg_level (d_cfg t) <> 0 ->
  DsInvRP (d_cfg t) wrap slid Ins toks t ->
  DsInvRP (d_cfg (params_set lv sg t)) wrap slid Ins toks (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg L0 [[h [m D]] P].
  split; [|exact (pend_ok_params Ins t lv sg P)].
  exists h, m. unfold ins_view in D |- *.
  rewrite ls_setls in D. rewrite setD_ls_twice in D.
  rewrite ls_setls. rewrite setD_ls_twice.
  rewrite (ls_params_lz lv sg t L0).
  exact (dsinv_params_lz_view _ _ _ _ t lv sg _ L0 D).
Qed.

Lemma hst_params_lz : forall wrap slid Ins toks t lv sg,
  dg_level (d_cfg t) <> 0 -> HSt (d_cfg t) wrap slid Ins toks t ->
  HSt (d_cfg (params_set lv sg t)) wrap slid Ins toks (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg L0 (D & S & B & F & A & I).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as Fr.
  pose proof (ls_params_lz lv sg t L0) as El.
  split; [exact (dsinvhp_params_lz _ _ _ _ t lv sg L0 D)|].
  split; [unfold ins_ok, ins_ok_l, ins_small, ins_small_l in *; rewrite El; exact S|].
  split; [unfold BsFloor in *; rewrite El, (dg_frame_maxd _ _ Fr); exact B|].
  split; [rewrite El; exact F|].
  split; [rewrite K1; exact A|].
  rewrite El. exact I.
Qed.

Lemma rst_params_lz : forall wrap slid Ins toks t lv sg,
  dg_level (d_cfg t) <> 0 -> RSt (d_cfg t) wrap slid Ins toks t ->
  RSt (d_cfg (params_set lv sg t)) wrap slid Ins toks (params_set lv sg t).
Proof.
  intros wrap slid Ins toks t lv sg L0 (D & S & B & F & A).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as Fr.
  pose proof (ls_params_lz lv sg t L0) as El.
  split; [exact (dsinvrp_params_lz _ _ _ _ t lv sg L0 D)|].
  split; [unfold ins_ok, ins_ok_l, ins_small, ins_small_l in *; rewrite El; exact S|].
  split; [unfold BsFloor in *; rewrite El, (dg_frame_maxd _ _ Fr); exact B|].
  split; [rewrite El; exact F|].
  rewrite K1. exact A.
Qed.

(* ========================================================================== *)
(** ** 3. The open states                                                       *)
(* ========================================================================== *)

Theorem m2_open_h_params : forall wbits t fed lv,
  m2_open_h wbits t fed -> 1 <= lv <= 9 -> m2_open_h wbits (params_set lv Z_HUFFMAN_ONLY t) fed.
Proof.
  intros wbits t fed lv H Hlv.
  unfold m2_open_h, m2_open_x in *.
  destruct H as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11).
  destruct (params_set_keeps lv Z_HUFFMAN_ONLY t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv Z_HUFFMAN_ONLY t) as Fr.
  assert (L0 : dg_level (d_cfg t) <> 0) by (destruct O10 as (_ & X & _); lia).
  exists hdr, its, slid, Ins, toks.
  split; [exact O1|]. split; [rewrite K3; exact O2|]. split; [rewrite K4; exact O3|].
  split; [rewrite K1; exact (m1_evs_ok_frame _ _ _ _ _ Fr O4)|].
  split; [exact O5|]. split; [rewrite K2, K1; exact O6|]. split; [rewrite K1, K8; exact O7|].
  split; [exact (hst_params_lz _ _ _ _ t lv _ L0 O8)|].
  split; [rewrite K1; exact O9|].
  split; [|exact (dfsnap_params _ _ t O11)].
  destruct O10 as (G & _ & S & Y). split; [exact (geomok2_frame _ _ _ _ Fr G)|].
  split; [rewrite ps_level_eq; exact Hlv|]. split; [rewrite ps_strategy_eq; reflexivity|].
  rewrite (dg_frame_symend _ _ Fr). exact Y.
Qed.

Theorem m2_open_r_params : forall wbits t fed lv,
  m2_open_r wbits t fed -> 1 <= lv <= 9 -> m2_open_r wbits (params_set lv Z_RLE t) fed.
Proof.
  intros wbits t fed lv H Hlv.
  unfold m2_open_r, m2_open_x in *.
  destruct H as (hdr & its & slid & Ins & toks & O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11).
  destruct (params_set_keeps lv Z_RLE t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv Z_RLE t) as Fr.
  assert (L0 : dg_level (d_cfg t) <> 0) by (destruct O10 as (_ & X & _); lia).
  exists hdr, its, slid, Ins, toks.
  split; [exact O1|]. split; [rewrite K3; exact O2|]. split; [rewrite K4; exact O3|].
  split; [rewrite K1; exact (m1_evs_ok_frame _ _ _ _ _ Fr O4)|].
  split; [exact O5|]. split; [rewrite K2, K1; exact O6|]. split; [rewrite K1, K8; exact O7|].
  split; [exact (rst_params_lz _ _ _ _ t lv _ L0 O8)|].
  split; [rewrite K1; exact O9|].
  split; [|exact (dfsnap_params _ _ t O11)].
  destruct O10 as (G & _ & S & Y). split; [exact (geomok2_frame _ _ _ _ Fr G)|].
  split; [rewrite ps_level_eq; exact Hlv|]. split; [rewrite ps_strategy_eq; reflexivity|].
  rewrite (dg_frame_symend _ _ Fr). exact Y.
Qed.
