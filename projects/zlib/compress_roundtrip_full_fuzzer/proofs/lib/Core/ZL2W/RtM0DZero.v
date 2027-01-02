(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM0DZero — M0 deflate, a piece (b) prerequisite (              ,           , NEW).

    At ZERO malloc junk, RT's junk entry is RT's clean reset: [rt_t0g G0 wrap 15 8 lv sg] (MEntryG: deflate_reset
    with S5's junk installed) equals [deflate_reset (cf_geom_g wrap lv 15 8 sg) wrap], the state M1's rt_dinit
    starts from.  So J2's entry relation at zero junk (MEntryG.dm_entry_g at G0) holds against the clean RT state,
    and the fresh-junk relation GzEq/DJunk.DJR carries the memory's real junk to it (dsr r1).

    The tree state is the only non-trivial part: S5's zero-junk trees differ from ts_new only where init_block
    rewrites them (the END_BLOCK frequency), so [tzf_ext] closes it.  functional_extensionality is used for the
    array fields (zarr = Z -> Z). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Trees
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtGzK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs
  Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz
  Core.Bridge.DMatch.MEntryG.
Local Open Scope Z_scope.


(** zero malloc junk *)
Definition G0 : N -> Z -> Z := fun _ _ => 0.

Lemma init_u16_0 : forall b i, init_u16 (fun _ => 0) b i = 0.
Proof. intros. reflexivity. Qed.

Lemma init_u32_0 : forall b i, init_u32 (fun _ => 0) b i = 0.
Proof. intros. reflexivity. Qed.

(** two trees that agree outside the cleared range [i, i + n) clear to the same tree *)
Lemma tzf_ext : forall n i t1 t2,
  PngModel.Trees.tr_dl t1 = PngModel.Trees.tr_dl t2 ->
  (forall j, ~ (i <= j < i + Z.of_nat n) -> PngModel.Trees.tr_fc t1 j = PngModel.Trees.tr_fc t2 j) ->
  PngModel.Trees.tree_zero_freq n i t1 = PngModel.Trees.tree_zero_freq n i t2.
Proof.
  induction n as [|n IH]; intros i t1 t2 Hdl Hfc; cbn [PngModel.Trees.tree_zero_freq].
  - destruct t1 as [f1 d1], t2 as [f2 d2]; cbn [PngModel.Trees.tr_fc PngModel.Trees.tr_dl] in *. subst d2. f_equal.
    apply functional_extensionality. intros j. apply Hfc. lia.
  - apply IH.
    + unfold PngModel.Trees.t_setfreq. cbn [PngModel.Trees.tr_dl]. exact Hdl.
    + intros j Hj. unfold PngModel.Trees.t_setfreq, Base.zset. cbn [PngModel.Trees.tr_fc].
      destruct (Z.eqb_spec j i) as [->|Hne]; [reflexivity|]. apply Hfc. lia.
Qed.

(** init_block on two tree states that agree on every field it keeps, and on the trees outside what it clears *)
Lemma init_block_ext : forall s1 s2,
  PngModel.Trees.ts_maxcode s1 = PngModel.Trees.ts_maxcode s2 -> PngModel.Trees.ts_blcount s1 =
    PngModel.Trees.ts_blcount s2 -> PngModel.Trees.ts_heap s1 = PngModel.Trees.ts_heap s2 ->
  PngModel.Trees.ts_heaplen s1 = PngModel.Trees.ts_heaplen s2 -> PngModel.Trees.ts_heapmax s1 =
    PngModel.Trees.ts_heapmax s2 -> PngModel.Trees.ts_depth s1 = PngModel.Trees.ts_depth s2 ->
  PngModel.Trees.ts_symbuf s1 = PngModel.Trees.ts_symbuf s2 -> PngModel.Trees.ts_bw s1 = PngModel.Trees.ts_bw s2 ->
  PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0 (PngModel.Trees.ts_trees s1 PngModel.Trees.TK_L)
    = PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0 (PngModel.Trees.ts_trees s2 PngModel.Trees.TK_L)
      ->
  PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0 (PngModel.Trees.ts_trees s1 PngModel.Trees.TK_D)
    = PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0 (PngModel.Trees.ts_trees s2 PngModel.Trees.TK_D)
      ->
  PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0 (PngModel.Trees.ts_trees s1 PngModel.Trees.TK_BL)
    = PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0 (PngModel.Trees.ts_trees s2
      PngModel.Trees.TK_BL) ->
  (forall k, k <> PngModel.Trees.TK_L -> k <> PngModel.Trees.TK_D -> k <> PngModel.Trees.TK_BL ->
    PngModel.Trees.ts_trees s1 k = PngModel.Trees.ts_trees s2 k) ->
  PngModel.Trees.init_block s1 = PngModel.Trees.init_block s2.
Proof.
  intros s1 s2 Hm Hc Hh Hl Hx Hd Hs Hb EL ED EB Hk.
  unfold PngModel.Trees.init_block.
  set (L1 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0 (PngModel.Trees.ts_trees s1
    PngModel.Trees.TK_L)) in *.
  set (D1 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0 (PngModel.Trees.ts_trees s1
    PngModel.Trees.TK_D)) in *.
  set (B1 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0 (PngModel.Trees.ts_trees s1
    PngModel.Trees.TK_BL)) in *.
  set (L2 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.L_CODES) 0 (PngModel.Trees.ts_trees s2
    PngModel.Trees.TK_L)) in *.
  set (D2 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.D_CODES) 0 (PngModel.Trees.ts_trees s2
    PngModel.Trees.TK_D)) in *.
  set (B2 := PngModel.Trees.tree_zero_freq (Z.to_nat PngModel.Trees.BL_CODES) 0 (PngModel.Trees.ts_trees s2
    PngModel.Trees.TK_BL)) in *.
  clearbody L1 D1 B1 L2 D2 B2. subst L2 D2 B2.
  cbv zeta.
  destruct s1 as [t1 m1 c1 h1 l1 x1 d1 y1 n1 o1 st1 a1 b1], s2 as [t2 m2 c2 h2 l2 x2 d2 y2 n2 o2 st2 a2 b2].
  cbn [PngModel.Trees.ts_maxcode PngModel.Trees.ts_blcount PngModel.Trees.ts_heap PngModel.Trees.ts_heaplen
    PngModel.Trees.ts_heapmax PngModel.Trees.ts_depth PngModel.Trees.ts_symbuf PngModel.Trees.ts_bw
    PngModel.Trees.ts_trees]
    in Hm, Hc, Hh, Hl, Hx, Hd, Hs, Hb, Hk.
  subst m2 c2 h2 l2 x2 d2 y2 b2.
  cbv beta iota delta [PngModel.Trees.set_matches PngModel.Trees.set_symnext PngModel.Trees.set_statlen
    PngModel.Trees.set_optlen PngModel.Trees.set_tree PngModel.Trees.set_trees
       PngModel.Trees.ts_trees PngModel.Trees.ts_maxcode PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
         PngModel.Trees.ts_heaplen PngModel.Trees.ts_heapmax PngModel.Trees.ts_depth PngModel.Trees.ts_symbuf
       PngModel.Trees.ts_symnext PngModel.Trees.ts_optlen PngModel.Trees.ts_statlen PngModel.Trees.ts_matches
         PngModel.Trees.ts_bw].
  assert (Et : (fun j => if Z.eqb j PngModel.Trees.TK_BL then B1 else if Z.eqb j PngModel.Trees.TK_D then D1
                         else if Z.eqb j PngModel.Trees.TK_L then PngModel.Trees.t_setfreq L1 PngModel.Trees.END_BLOCK 1
                           else t1 j)
             = (fun j => if Z.eqb j PngModel.Trees.TK_BL then B1 else if Z.eqb j PngModel.Trees.TK_D then D1
                         else if Z.eqb j PngModel.Trees.TK_L then PngModel.Trees.t_setfreq L1 PngModel.Trees.END_BLOCK 1
                           else t2 j)).
  { apply functional_extensionality. intros j.
    destruct (Z.eqb_spec j PngModel.Trees.TK_BL); [reflexivity|].
    destruct (Z.eqb_spec j PngModel.Trees.TK_D); [reflexivity|].
    destruct (Z.eqb_spec j PngModel.Trees.TK_L); [reflexivity|].
    apply Hk; assumption. }
  rewrite Et. reflexivity.
Qed.

Section Zero.
Variables (wrap lv sg : Z).

Let s0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateState.deflate_state :=
  MEntryG.dinitG G0 wrap 15 8 lv sg.

Lemma nn_in_0 : forall n off i, MEntryGz.nn_in n (DeflateState.arr_u16_of (fun _ => 0) off 4 n) i = 0.
Proof.
  intros n off i. unfold MEntryGz.nn_in. unfold DeflateState.arr_u16_of. rewrite arr_get_init, init_u16_0.
  destruct ((0 <=? i) && (i <? n) && (0 <=? 0)); reflexivity.
Qed.

Local Ltac zproj :=
  cbv beta iota delta [PngModel.Trees.set_bw RtGzK.ts_keep MEntryGz.ts_of PngModel.Trees.ts_new
    PngModel.Trees.ts_maxcode PngModel.Trees.ts_blcount PngModel.Trees.ts_heap
                       PngModel.Trees.ts_heaplen PngModel.Trees.ts_heapmax PngModel.Trees.ts_depth
                         PngModel.Trees.ts_symbuf PngModel.Trees.ts_bw PngModel.Trees.ts_trees
                       s0 MEntryG.dinitG ubsan_halts.Z.RefDeflSafeI5b.dFg G0
                       DeflateState.ds_l_max_code DeflateState.ds_d_max_code DeflateState.ds_bl_max_code
                       DeflateState.ds_bl_count DeflateState.ds_heap DeflateState.ds_heap_len
                       DeflateState.ds_heap_max DeflateState.ds_depth
                       DeflateState.ds_dyn_ltree_fc DeflateState.ds_dyn_ltree_dl
                       DeflateState.ds_dyn_dtree_fc DeflateState.ds_dyn_dtree_dl
                       DeflateState.ds_bl_tree_fc DeflateState.ds_bl_tree_dl
                       MEntryGz.tree_of PngModel.Trees.tr_fc PngModel.Trees.tr_dl PngModel.Trees.tzero Base.zzero
                         Base.zconst].

(** [zproj], and the tree-kind tests at a concrete kind *)
Local Ltac zprojk := zproj; cbv beta iota delta [Z.eqb Pos.eqb PngModel.Trees.TK_L PngModel.Trees.TK_D
  PngModel.Trees.TK_BL].

Lemma ts_keep_G0 : PngModel.Trees.tr_init (RtGzK.ts_keep (MEntryGz.ts_of s0)) = PngModel.Trees.tr_init
  PngModel.Trees.ts_new.
Proof.
  unfold PngModel.Trees.tr_init. apply init_block_ext.
  - (* the three max codes *)
    zproj. apply functional_extensionality. intros k.
    destruct (k =? PngModel.Trees.TK_L); [reflexivity|]. destruct (k =? PngModel.Trees.TK_D); reflexivity.
  - (* bl_count *)
    zproj. apply functional_extensionality. intros b. unfold DeflateState.arr_u16_of. rewrite arr_get_init.
    destruct ((0 <=? b) && (b <? 16)); reflexivity.
  - (* heap *)
    zproj. apply functional_extensionality. intros i. unfold DeflateState.arr_s32_of. rewrite arr_get_init.
    reflexivity.
  - zproj. reflexivity.
  - zproj. reflexivity.
  - (* depth *)
    zproj. apply functional_extensionality. intros i. unfold DeflateState.arr_u8_of. rewrite arr_get_init.
    reflexivity.
  - zproj. reflexivity.
  - zproj. reflexivity.
  - (* the literal tree: S5's frequencies differ only where init_block clears them *)
    apply tzf_ext.
    + zproj. apply functional_extensionality. intros i. apply nn_in_0.
    + intros j Hj. zprojk. unfold DeflateState.arr_u16_of.
      rewrite arr_get_set, arr_get_fill, arr_get_init, init_u16_0.
      change PngModel.Trees.L_CODES with 286 in Hj. change (Z.of_nat (Z.to_nat 286)) with 286 in Hj.
      destruct ((_ =? j) && _) eqn:E1.
      * exfalso. apply andb_true_iff in E1 as [E1 _]. apply Z.eqb_eq in E1. cbv in E1. subst j. lia.
      * destruct ((0 <=? j) && _ && _) eqn:E2; [|reflexivity].
        exfalso. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in E2. destruct E2 as [[E2a E2b] _].
        match type of E2b with _ < _ + Z.max 0 ?c => change c with 286 in E2b end.
        lia.
  - (* the distance tree *)
    apply tzf_ext.
    + zproj. apply functional_extensionality. intros i. apply nn_in_0.
    + intros j Hj. zprojk. unfold DeflateState.arr_u16_of.
      rewrite arr_get_fill, arr_get_init, init_u16_0.
      change PngModel.Trees.D_CODES with 30 in Hj. change (Z.of_nat (Z.to_nat 30)) with 30 in Hj.
      destruct ((0 <=? j) && _ && _) eqn:E2; [|reflexivity].
      exfalso. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in E2. destruct E2 as [[E2a E2b] _].
      match type of E2b with _ < _ + Z.max 0 ?c => change c with 30 in E2b end.
      lia.
  - (* the bit-length tree *)
    apply tzf_ext.
    + zproj. apply functional_extensionality. intros i. apply nn_in_0.
    + intros j Hj. zprojk. unfold DeflateState.arr_u16_of.
      rewrite arr_get_fill, arr_get_init, init_u16_0.
      change PngModel.Trees.BL_CODES with 19 in Hj. change (Z.of_nat (Z.to_nat 19)) with 19 in Hj.
      destruct ((0 <=? j) && _ && _) eqn:E2; [|reflexivity].
      exfalso. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in E2. destruct E2 as [[E2a E2b] _].
      match type of E2b with _ < _ + Z.max 0 ?c => change c with 19 in E2b end.
      lia.
  - (* every other tree slot: ts_of answers the bit-length tree, all zero at zero junk *)
    intros k HL HD HB. zproj.
    destruct (Z.eqb_spec k PngModel.Trees.TK_L) as [E|_]; [exfalso; exact (HL E)|].
    destruct (Z.eqb_spec k PngModel.Trees.TK_D) as [E|_]; [exfalso; exact (HD E)|].
    unfold MEntryGz.tree_of, PngModel.Trees.tzero, Base.zzero, Base.zconst. f_equal.
    + apply functional_extensionality. intros i. unfold DeflateState.arr_u16_of.
      rewrite arr_get_fill, arr_get_init, init_u16_0.
      destruct (_ && _ && _); reflexivity.
    + apply functional_extensionality. intros i. apply nn_in_0.
Qed.

(** THE LEMMA: at zero junk, RT's junk entry is RT's clean reset *)
Lemma rt_t0g_G0 : MEntryG.rt_t0g G0 wrap 15 8 lv sg = PngModel.Deflate.deflate_reset (cf_geom_g wrap lv 15 8 sg) wrap.
Proof.
  unfold MEntryG.rt_t0g. change (MEntryG.dinitG G0 wrap 15 8 lv sg) with s0.
  unfold RtGzK.setD_junkk.
  change (RtGzK.jk_ts (MEntryGz.jk_of s0)) with (MEntryGz.ts_of s0).
  rewrite ts_keep_G0.
  assert (Ew : RtGzK.jk_win (MEntryGz.jk_of s0) = Base.zzero).
  { change (RtGzK.jk_win (MEntryGz.jk_of s0)) with (fun i => arr_get (DeflateState.ds_window s0) i).
    apply functional_extensionality. intros i.
    cbv beta iota delta [s0 MEntryG.dinitG ubsan_halts.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_window Base.zzero
      Base.zconst].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_bytes. rewrite
      arr_get_init. reflexivity. }
  assert (Ep : RtGzK.jk_prev (MEntryGz.jk_of s0) = Base.zzero).
  { change (RtGzK.jk_prev (MEntryGz.jk_of s0)) with (fun i => arr_get (DeflateState.ds_prev s0) i).
    apply functional_extensionality. intros i.
    cbv beta iota delta [s0 MEntryG.dinitG ubsan_halts.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_prev Base.zzero
      Base.zconst].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.Deflate.blk_ush. rewrite arr_get_init.
      reflexivity. }
  assert (Epm : RtGzK.jk_pm (MEntryGz.jk_of s0) = 0).
  { change (RtGzK.jk_pm (MEntryGz.jk_of s0)) with (DeflateState.ds_prev_match s0).
    cbv beta iota delta [s0 MEntryG.dinitG ubsan_halts.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_prev_match]. reflexivity.
      }
  assert (Ems : RtGzK.jk_ms (MEntryGz.jk_of s0) = 0).
  { change (RtGzK.jk_ms (MEntryGz.jk_of s0)) with (DeflateState.ds_match_start s0).
    cbv beta iota delta [s0 MEntryG.dinitG ubsan_halts.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_match_start].
      reflexivity. }
  rewrite Ew, Ep, Epm, Ems.
  reflexivity.
Qed.

End Zero.
