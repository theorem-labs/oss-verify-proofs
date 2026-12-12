(** * ZL2W.RtM0DZero — M0 deflate, a piece (b) prerequisite (              ,           , NEW).

    At ZERO malloc junk, RT's junk entry is RT's clean reset: [rt_t0g G0 wrap 15 8 lv sg] (MEntryG: deflate_reset
    with S5's junk installed) equals [deflate_reset (cf_geom_g wrap lv 15 8 sg) wrap], the state M1's rt_dinit
    starts from.  So J2's entry relation at zero junk (MEntryG.dm_entry_g at G0) holds against the clean RT state,
    and the fresh-junk relation GzEq/DJunk.DJR carries the memory's real junk to it (dsr r1).

    The tree state is the only non-trivial part: S5's zero-junk trees differ from ts_new only where init_block
    rewrites them (the END_BLOCK frequency), so [tzf_ext] closes it.  functional_extensionality is used for the
    array fields (zarr = Z -> Z). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtGzK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MEntryGz MEntryG.
Local Open Scope Z_scope.

Module RT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Trees.
(* kitfix4 alias stage: Module RB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Base expanded *)
(* kitfix4 alias stage: Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module MGz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz expanded *)
(* kitfix4 alias stage: Module MGg := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG expanded *)
(* kitfix4 alias stage: Module RK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.RtGzK expanded *)
(* kitfix4 alias stage: Module SI5b := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b expanded *)

(** zero malloc junk *)
Definition G0 : N -> Z -> Z := fun _ _ => 0.

Lemma init_u16_0 : forall b i, init_u16 (fun _ => 0) b i = 0.
Proof. intros. reflexivity. Qed.

Lemma init_u32_0 : forall b i, init_u32 (fun _ => 0) b i = 0.
Proof. intros. reflexivity. Qed.

(** two trees that agree outside the cleared range [i, i + n) clear to the same tree *)
Lemma tzf_ext : forall n i t1 t2,
  RT.tr_dl t1 = RT.tr_dl t2 ->
  (forall j, ~ (i <= j < i + Z.of_nat n) -> RT.tr_fc t1 j = RT.tr_fc t2 j) ->
  RT.tree_zero_freq n i t1 = RT.tree_zero_freq n i t2.
Proof.
  induction n as [|n IH]; intros i t1 t2 Hdl Hfc; cbn [RT.tree_zero_freq].
  - destruct t1 as [f1 d1], t2 as [f2 d2]; cbn [RT.tr_fc RT.tr_dl] in *. subst d2. f_equal.
    apply functional_extensionality. intros j. apply Hfc. lia.
  - apply IH.
    + unfold RT.t_setfreq. cbn [RT.tr_dl]. exact Hdl.
    + intros j Hj. unfold RT.t_setfreq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zset. cbn [RT.tr_fc].
      destruct (Z.eqb_spec j i) as [->|Hne]; [reflexivity|]. apply Hfc. lia.
Qed.

(** init_block on two tree states that agree on every field it keeps, and on the trees outside what it clears *)
Lemma init_block_ext : forall s1 s2,
  RT.ts_maxcode s1 = RT.ts_maxcode s2 -> RT.ts_blcount s1 = RT.ts_blcount s2 -> RT.ts_heap s1 = RT.ts_heap s2 ->
  RT.ts_heaplen s1 = RT.ts_heaplen s2 -> RT.ts_heapmax s1 = RT.ts_heapmax s2 -> RT.ts_depth s1 = RT.ts_depth s2 ->
  RT.ts_symbuf s1 = RT.ts_symbuf s2 -> RT.ts_bw s1 = RT.ts_bw s2 ->
  RT.tree_zero_freq (Z.to_nat RT.L_CODES) 0 (RT.ts_trees s1 RT.TK_L)
    = RT.tree_zero_freq (Z.to_nat RT.L_CODES) 0 (RT.ts_trees s2 RT.TK_L) ->
  RT.tree_zero_freq (Z.to_nat RT.D_CODES) 0 (RT.ts_trees s1 RT.TK_D)
    = RT.tree_zero_freq (Z.to_nat RT.D_CODES) 0 (RT.ts_trees s2 RT.TK_D) ->
  RT.tree_zero_freq (Z.to_nat RT.BL_CODES) 0 (RT.ts_trees s1 RT.TK_BL)
    = RT.tree_zero_freq (Z.to_nat RT.BL_CODES) 0 (RT.ts_trees s2 RT.TK_BL) ->
  (forall k, k <> RT.TK_L -> k <> RT.TK_D -> k <> RT.TK_BL -> RT.ts_trees s1 k = RT.ts_trees s2 k) ->
  RT.init_block s1 = RT.init_block s2.
Proof.
  intros s1 s2 Hm Hc Hh Hl Hx Hd Hs Hb EL ED EB Hk.
  unfold RT.init_block.
  set (L1 := RT.tree_zero_freq (Z.to_nat RT.L_CODES) 0 (RT.ts_trees s1 RT.TK_L)) in *.
  set (D1 := RT.tree_zero_freq (Z.to_nat RT.D_CODES) 0 (RT.ts_trees s1 RT.TK_D)) in *.
  set (B1 := RT.tree_zero_freq (Z.to_nat RT.BL_CODES) 0 (RT.ts_trees s1 RT.TK_BL)) in *.
  set (L2 := RT.tree_zero_freq (Z.to_nat RT.L_CODES) 0 (RT.ts_trees s2 RT.TK_L)) in *.
  set (D2 := RT.tree_zero_freq (Z.to_nat RT.D_CODES) 0 (RT.ts_trees s2 RT.TK_D)) in *.
  set (B2 := RT.tree_zero_freq (Z.to_nat RT.BL_CODES) 0 (RT.ts_trees s2 RT.TK_BL)) in *.
  clearbody L1 D1 B1 L2 D2 B2. subst L2 D2 B2.
  cbv zeta.
  destruct s1 as [t1 m1 c1 h1 l1 x1 d1 y1 n1 o1 st1 a1 b1], s2 as [t2 m2 c2 h2 l2 x2 d2 y2 n2 o2 st2 a2 b2].
  cbn [RT.ts_maxcode RT.ts_blcount RT.ts_heap RT.ts_heaplen RT.ts_heapmax RT.ts_depth RT.ts_symbuf RT.ts_bw RT.ts_trees]
    in Hm, Hc, Hh, Hl, Hx, Hd, Hs, Hb, Hk.
  subst m2 c2 h2 l2 x2 d2 y2 b2.
  cbv beta iota delta [RT.set_matches RT.set_symnext RT.set_statlen RT.set_optlen RT.set_tree RT.set_trees
       RT.ts_trees RT.ts_maxcode RT.ts_blcount RT.ts_heap RT.ts_heaplen RT.ts_heapmax RT.ts_depth RT.ts_symbuf
       RT.ts_symnext RT.ts_optlen RT.ts_statlen RT.ts_matches RT.ts_bw].
  assert (Et : (fun j => if Z.eqb j RT.TK_BL then B1 else if Z.eqb j RT.TK_D then D1
                         else if Z.eqb j RT.TK_L then RT.t_setfreq L1 RT.END_BLOCK 1 else t1 j)
             = (fun j => if Z.eqb j RT.TK_BL then B1 else if Z.eqb j RT.TK_D then D1
                         else if Z.eqb j RT.TK_L then RT.t_setfreq L1 RT.END_BLOCK 1 else t2 j)).
  { apply functional_extensionality. intros j.
    destruct (Z.eqb_spec j RT.TK_BL); [reflexivity|].
    destruct (Z.eqb_spec j RT.TK_D); [reflexivity|].
    destruct (Z.eqb_spec j RT.TK_L); [reflexivity|].
    apply Hk; assumption. }
  rewrite Et. reflexivity.
Qed.

Section Zero.
Variables (wrap lv sg : Z).

Let s0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG G0 wrap 15 8 lv sg.

Lemma nn_in_0 : forall n off i, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.nn_in n (DeflateState.arr_u16_of (fun _ => 0) off 4 n) i = 0.
Proof.
  intros n off i. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.nn_in. unfold DeflateState.arr_u16_of. rewrite arr_get_init, init_u16_0.
  destruct ((0 <=? i) && (i <? n) && (0 <=? 0)); reflexivity.
Qed.

Local Ltac zproj :=
  cbv beta iota delta [RT.set_bw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.ts_keep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.ts_of RT.ts_new RT.ts_maxcode RT.ts_blcount RT.ts_heap
                       RT.ts_heaplen RT.ts_heapmax RT.ts_depth RT.ts_symbuf RT.ts_bw RT.ts_trees
                       s0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg G0
                       DeflateState.ds_l_max_code DeflateState.ds_d_max_code DeflateState.ds_bl_max_code
                       DeflateState.ds_bl_count DeflateState.ds_heap DeflateState.ds_heap_len
                       DeflateState.ds_heap_max DeflateState.ds_depth
                       DeflateState.ds_dyn_ltree_fc DeflateState.ds_dyn_ltree_dl
                       DeflateState.ds_dyn_dtree_fc DeflateState.ds_dyn_dtree_dl
                       DeflateState.ds_bl_tree_fc DeflateState.ds_bl_tree_dl
                       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.tree_of RT.tr_fc RT.tr_dl RT.tzero OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zconst].

(** [zproj], and the tree-kind tests at a concrete kind *)
Local Ltac zprojk := zproj; cbv beta iota delta [Z.eqb Pos.eqb RT.TK_L RT.TK_D RT.TK_BL].

Lemma ts_keep_G0 : RT.tr_init (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.ts_keep (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.ts_of s0)) = RT.tr_init RT.ts_new.
Proof.
  unfold RT.tr_init. apply init_block_ext.
  - (* the three max codes *)
    zproj. apply functional_extensionality. intros k.
    destruct (k =? RT.TK_L); [reflexivity|]. destruct (k =? RT.TK_D); reflexivity.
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
      change RT.L_CODES with 286 in Hj. change (Z.of_nat (Z.to_nat 286)) with 286 in Hj.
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
      change RT.D_CODES with 30 in Hj. change (Z.of_nat (Z.to_nat 30)) with 30 in Hj.
      destruct ((0 <=? j) && _ && _) eqn:E2; [|reflexivity].
      exfalso. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in E2. destruct E2 as [[E2a E2b] _].
      match type of E2b with _ < _ + Z.max 0 ?c => change c with 30 in E2b end.
      lia.
  - (* the bit-length tree *)
    apply tzf_ext.
    + zproj. apply functional_extensionality. intros i. apply nn_in_0.
    + intros j Hj. zprojk. unfold DeflateState.arr_u16_of.
      rewrite arr_get_fill, arr_get_init, init_u16_0.
      change RT.BL_CODES with 19 in Hj. change (Z.of_nat (Z.to_nat 19)) with 19 in Hj.
      destruct ((0 <=? j) && _ && _) eqn:E2; [|reflexivity].
      exfalso. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in E2. destruct E2 as [[E2a E2b] _].
      match type of E2b with _ < _ + Z.max 0 ?c => change c with 19 in E2b end.
      lia.
  - (* every other tree slot: ts_of answers the bit-length tree, all zero at zero junk *)
    intros k HL HD HB. zproj.
    destruct (Z.eqb_spec k RT.TK_L) as [E|_]; [exfalso; exact (HL E)|].
    destruct (Z.eqb_spec k RT.TK_D) as [E|_]; [exfalso; exact (HD E)|].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.tree_of, RT.tzero, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zconst. f_equal.
    + apply functional_extensionality. intros i. unfold DeflateState.arr_u16_of.
      rewrite arr_get_fill, arr_get_init, init_u16_0.
      destruct (_ && _ && _); reflexivity.
    + apply functional_extensionality. intros i. apply nn_in_0.
Qed.

(** THE LEMMA: at zero junk, RT's junk entry is RT's clean reset *)
Lemma rt_t0g_G0 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.rt_t0g G0 wrap 15 8 lv sg = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (cf_geom_g wrap lv 15 8 sg) wrap.
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.rt_t0g. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG G0 wrap 15 8 lv sg) with s0.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.setD_junkk.
  change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_ts (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.ts_of s0).
  rewrite ts_keep_G0.
  assert (Ew : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_win (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_win (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0)) with (fun i => arr_get (DeflateState.ds_window s0) i).
    apply functional_extensionality. intros i.
    cbv beta iota delta [s0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_window OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zconst].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.blk_bytes. rewrite arr_get_init. reflexivity. }
  assert (Ep : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_prev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_prev (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0)) with (fun i => arr_get (DeflateState.ds_prev s0) i).
    apply functional_extensionality. intros i.
    cbv beta iota delta [s0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_prev OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zzero OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.zconst].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.blk_ush. rewrite arr_get_init. reflexivity. }
  assert (Epm : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_pm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0) = 0).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_pm (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0)) with (DeflateState.ds_prev_match s0).
    cbv beta iota delta [s0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_prev_match]. reflexivity. }
  assert (Ems : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_ms (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0) = 0).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtGzK.jk_ms (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryGz.jk_of s0)) with (DeflateState.ds_match_start s0).
    cbv beta iota delta [s0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b.dFg G0 DeflateState.ds_match_start]. reflexivity. }
  rewrite Ew, Ep, Epm, Ems.
  reflexivity.
Qed.

End Zero.
