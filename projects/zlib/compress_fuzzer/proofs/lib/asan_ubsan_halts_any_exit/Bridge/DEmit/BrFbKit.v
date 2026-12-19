(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrFbKit — the pieces [_tr_flush_block] is assembled from.

    - [fb_entry_of]: [em_core] and [fb_lz] give S5's flush-entry record
      [fb_entry], so S5's closed safety facts for the flush apply ([E5]'s
      [emit_facts], [X6n], [tree_phase], and [FB_CALL]).
    - RT's [_tr_flush_block] at [level > 0] split the way S5's
      [FlushBlockModel.tr_flush_block_eq] splits S5's: the tree phase, the
      branch choice ([rt_branch]), the block's bits ([rt_emit_bw]) and the
      final [init_block] / [bi_windup] ([rt_fin]); [branch_agree] shows the
      two branch choices agree.
    - Frames: [gl_view] (every field [geom_rel] and [lz_rel] read is one S5
      [keeps], so S5's [fp_keep] carries it across the flush), [nbw] facts.
    - The room for a block body ([cb_all_ok]: S5's [sbs_ok] from the final
      bit position), the dynamic header as [send_all_trees] ([hX13_sat]),
      and the last [bi_windup] with exactly the room S5's [post_ok] gives
      ([br_bi_windup_fin]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees TreeModel SendModel FlushBlockModel DeflateOverlay
  RefDeflSafeFB RefDeflSafeE1 RefDeflSafeE4 RefDeflSafeE5 RefFlushBlk12 CompressModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.Risk Require OvKit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrSendAll BrStored.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require BrBuildTree BrBlTree.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrFbKit () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT3TSt00C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4prod00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DTreeDefs7scan_tsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT4TK_LC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT:ts_maxcodeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT4TK_DC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT:build_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT5TK_BLC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT8bbl_scanC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT8BL_CODESK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT8ts_treesC56Stdlib6ZArith6BinInt1Z3subK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT:set_optlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT3u64C56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT9ts_optlenC56Stdlib6ZArith6BinInt1Z3mulK47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02I47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT9ts_symbufC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT:ts_symnextI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT5ts_bwC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit;BrBuildTreeCrt_build_tree_frameC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT:ts_matchesK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2RT=build_bl_treeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrBlTree9rt_bbl_eqI:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=deflate_state00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS5cstrm00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_ltree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8set_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_ltree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_dtree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_dtree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_bl_tree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_bl_tree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_bl_countC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7ds_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8ds_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_l_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_d_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_bl_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_heap_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_heap_maxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_opt_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_static_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_dyn_ltree_fc__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_dyn_ltree_dl__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_dyn_dtree_fc__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_dyn_dtree_dl__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_bl_tree_fc__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_bl_tree_dl__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_l_max_code__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_d_max_code__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_bl_max_code__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_bl_count__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsAds_heap__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_heap_len__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_heap_max__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsBds_depth__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsDds_opt_len__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_static_len__set_strmC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsDds_matches__set_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9BrSendAll3nbwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl6bw_relC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl8pend_relC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS9ds_bi_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut6bw_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_bi_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut8bw_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_outK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_pendingC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT9bi_windupC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface7arr_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_pending_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut9bw_windupC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufI47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9DEmitDefs2DT9put_shortC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8put_byteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_put_shortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut;bw_put_byteC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_pending__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsFds_pending__set_bi_bufC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrStoredApending_put_shortC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6BrBits=sim_put_shortK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega=RingMicromega3Op203C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9put_shortC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base2u8C56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base3u16C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState5cstrm00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel8ZBitsOut@bw_put_short_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8put_byteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit8BrStored@pending_put_byteC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge6BrBits<sim_put_byte".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module FB := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeFB.
Module E1 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeE1.
Module E4 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeE4.
Module E5 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefDeflSafeE5.
Module FB12 := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefFlushBlk12.

(* ------------------------------------------------------------------------- *)
(* 1.  S5's flush-entry record from the bridge's side conditions             *)
(* ------------------------------------------------------------------------- *)

Lemma fb_entry_of : forall s t pre_out pre_in last,
  dst_rel s t pre_out pre_in -> em_core s -> fb_lz t -> 0 <= last <= 1 -> FB.fb_entry s last.
Proof.
  intros s t pre_out pre_in last (Hg & Hl & _ & _ & _ & _) H (W1 & W2 & W3 & W4 & W5 & W6 & W7) Hlast.
  unfold geom_rel in Hg. cbv zeta in Hg. destruct Hg as (_ & _ & _ & Hws & _).
  unfold lz_rel in Hl. cbv zeta in Hl.
  destruct Hl as (Lw & _ & _ & Rw & _ & _ & _ & _ & Lbs & _ & _ & _ & Lss & _ & Lla & _).
  destruct H as [Elev Estr Edt Elbs Elbs2 Epbl Esymend Epend Epout Ebiv Ebib Epbb Etout Eaout Eroom
                 Esn Ensym Esyms Ehist Eopt Estat Etl Efc Edl Edep Eblc].
  constructor.
  - exact Hlast.
  - rewrite Lss, Lbs. exact W5.
  - rewrite Lbs. exact W6.
  - rewrite Lss, Hws. lia.
  - rewrite Lla, Hws. lia.
  - rewrite Hws. exact W1.
  - rewrite Lw, Hws. exact W2.
  - intros j Hj. rewrite (Rw j) by lia. apply W7. lia.
  - exact Elev.
  - exact Estr.
  - exact Edt.
  - exact Elbs.
  - exact Epbl.
  - exact Esymend.
  - exact Epend.
  - exact Epout.
  - exact Ebiv.
  - exact Ebib.
  - exact Epbb.
  - lia.
  - exact Eaout.
  - exact Esn.
  - exact Ensym.
  - exact Esyms.
  - exact Ehist.
  - exact Eopt.
  - exact Estat.
  - exact Etl.
  - exact Efc.
  - exact Edl.
  - exact Edep.
  - exact Eblc.
  - exact Elbs2.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  RT's [_tr_flush_block] split into phases                              *)
(* ------------------------------------------------------------------------- *)

(** The branch: 2 stored, 0 static, 1 dynamic (S5's [tfb_branch] numbering). *)
Definition rt_branch (buf : option (list Z)) (sl strategy : Z) (s2 : RT.TSt) : Z :=
  let static_lenb := RT.u64 (RT.ts_statlen s2 + 3 + 7) / 8 in
  let opt_lenb0 := RT.u64 (RT.ts_optlen s2 + 3 + 7) / 8 in
  let opt_lenb := if (Z.leb static_lenb opt_lenb0) || (Z.eqb strategy RT.Z_FIXED) then static_lenb else opt_lenb0 in
  if (match buf with Some _ => true | None => false end) && (sl + 4 <=? opt_lenb) then 2
  else if static_lenb =? opt_lenb then 0 else 1.

(** The bit writer after the block. *)
Definition rt_emit_bw (d : Z) (buf : option (list Z)) (sl last mbi : Z) (s2 : RT.TSt) : ZBitsOut.BW :=
  if d =? 2 then
    match buf with Some dat => RT.ts_bw (RT.tr_stored_block dat sl last s2) | None => RT.ts_bw s2 end
  else if d =? 0 then
    RT.compress_block (RT.ts_symbuf s2) (RT.ts_symnext s2) RT.static_ltree RT.static_dtree
      (ZBitsOut.bw_send_bits (Z.shiftl RT.STATIC_TREES 1 + last) 3 (RT.ts_bw s2))
  else
    RT.compress_block (RT.ts_symbuf s2) (RT.ts_symnext s2) (RT.ts_trees s2 RT.TK_L) (RT.ts_trees s2 RT.TK_D)
      (RT.send_all_trees (RT.ts_maxcode s2 RT.TK_L + 1) (RT.ts_maxcode s2 RT.TK_D + 1) (mbi + 1)
         (RT.set_bw (ZBitsOut.bw_send_bits (Z.shiftl RT.DYN_TREES 1 + last) 3 (RT.ts_bw s2)) s2)).

Definition rt_fin (last : Z) (s4 : RT.TSt) : RT.TSt :=
  let s5 := RT.init_block s4 in
  if Z.eqb last 0 then s5 else RT.set_bw (ZBitsOut.bw_windup (RT.ts_bw s5)) s5.

Lemma rt_fb_split : forall buf sl last level strategy dtype ts, 0 < level ->
  RT.tr_flush_block buf sl last level strategy dtype ts =
  (if Z.eqb dtype RT.Z_UNKNOWN then RT.detect_data_type (RT.ts_trees ts RT.TK_L) else dtype,
   let p := RT.build_bl_tree (RT.build_tree RT.TK_D (RT.build_tree RT.TK_L ts)) in
   rt_fin last (RT.set_bw (rt_emit_bw (rt_branch buf sl strategy (snd p)) buf sl last (fst p) (snd p)) (snd p))).
Proof.
  intros buf sl last level strategy dtype ts Hl.
  unfold RT.tr_flush_block. replace (0 <? level) with true by (symmetry; apply Z.ltb_lt; exact Hl).
  cbv beta iota. unfold rt_branch. cbv zeta.
  (* opaque from here on: no unification step may evaluate the tree phase *)
  generalize (RT.build_bl_tree (RT.build_tree RT.TK_D (RT.build_tree RT.TK_L ts))) as p. intros p.
  generalize (RT.u64 (RT.ts_statlen (snd p) + 3 + 7) / 8) as A. intros A.
  generalize (RT.u64 (RT.ts_optlen (snd p) + 3 + 7) / 8) as B. intros B.
  generalize (if (A <=? B) || (strategy =? RT.Z_FIXED) then A else B) as O. intros O.
  destruct buf as [dat|]; [destruct (sl + 4 <=? O)|]; cbn [andb]; [reflexivity| |]; destruct (A =? O); reflexivity.
Qed.

(** The two branch choices agree. *)
Lemma branch_agree : forall X6 s2 (sbuf : option Z) (rbuf : option (list Z)) len,
  trel X6 s2 -> 0 <= DS.ds_opt_len X6 < 2 ^ 40 -> 0 <= DS.ds_static_len X6 < 2 ^ 40 -> 0 <= len < 2 ^ 40 ->
  FBM.is_some sbuf = match rbuf with Some _ => true | None => false end ->
  FBM.tfb_branch X6 sbuf len = rt_branch rbuf len (DS.ds_strategy X6) s2.
Proof.
  intros X6 s2 sbuf rbuf len HT HO HS HL HB.
  pose proof HT as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EO & ES & _).
  unfold FBM.tfb_branch, rt_branch. cbv zeta.
  rewrite <- EO, <- ES.
  rewrite !wrap64_id by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  unfold RT.u64. rewrite !(Z.mod_small (_ + 3 + 7)) by lia.
  change RT.Z_FIXED with Z_FIXED.
  rewrite HB, andb_comm. reflexivity.
Qed.

(** RT's tree phase leaves the symbols and the bit writer alone. *)
Lemma rt_bbl_frame : forall ts,
  RT.ts_symbuf (snd (RT.build_bl_tree ts)) = RT.ts_symbuf ts
  /\ RT.ts_symnext (snd (RT.build_bl_tree ts)) = RT.ts_symnext ts
  /\ RT.ts_bw (snd (RT.build_bl_tree ts)) = RT.ts_bw ts.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrFbKit ()) [] "p%1p'2g0000S10g001OS11g001mg002MS12Q10O2S13g002kS14g004PS15g005nS16f0Q15O2f0O3S17Q10Q14g007RS18Q16f0Q18O2f0O3Q10g0090S19g00:TS1:f0O2S1;Q10g00<3S1<g00=Ug00=lg00>LS1=O1g00?ng00@MO1O2S1>g00@lS1?f0Q1:O2g00BNQ1=g00BkS1@g00CIS1AO1O2S1BO3Q12g00CnS1CQ12Q10f0g00DNS1Dg00F2S1Eg00GOS1FQ1FQ1FQ1Fg00GlS1Gf1O1g00IOS1HQ1@g00IlS1IQ1AO1O1S1JQ1Ff0Q1@Q1AO1O2O2O2Q1@Q1Ig00JQS1KQ1AO1O1O1S1LO2Q1LO2Q1@Q1KQ1KQ1AO1O1O1S1MO2O1f1O2O4i203mbipB2120i212t3pB2121i222t2pB2122i232t1pB2123S1NQ13g00K6S1Og00KQS1Pg00KkS1Qg00MIS1Rg00NlS1SQ12Q10f0O3S1TO1Q1Rf1O1O3Q1OQ1PQ12g00OIS1UQ1TO1Q1Uf1O1O3Q1Pg00PmS1Vg00ROS1WQ1TO1Q1Wf1O1O3O2O2i241ppB0124Q14Q18Q16Q17Q18O2Q17O3S1XQ10g00SnQ1:f0O2Q1OQ1PQ1QQ1RQ1;O1Q1Rf0O1O3Q1OQ1PQ12Q1UQ1;O1Q1Uf0O1O3Q1OQ1PQ12g00UaS1YQ1;O1Q1Yf0O1O3Q1PQ1VQ1WQ1;O1Q1Wf0O1O3O2O2O2Q1OQ1PQ1QQ1RQ19Q1:f1O2S1ZO1Q1Rf1O1O3Q1OQ1PQ12Q1UQ1ZO1Q1Uf1O1O3Q1OQ1PQ12Q1YQ1ZO1Q1Yf1O1O3Q1PQ1VQ1WQ1ZO1Q1Wf1O1O3O2O2Q1OQ1PQ1QQ1RQ1DQ1EQ1FQ1FQ1FQ1FQ1GQ19Q1:f2O2S1[O1Q1HQ1JQ1FQ1<Q1>Q1?Q1[Q1:O2Q1BO3Q1@Q1AO1O2O2O2Q1LO2Q1LO2Q1MO2O1Q1[O2S1\O1Q1Rf3O1O3Q1OQ1PQ12Q1UQ1\O1Q1Uf3O1O3Q1PQ1VQ1WQ1\O1Q1Wf3O1O3O2O2f0Q1PQ1QQ1RQ19Q1:f3O2O1Q1Rf3O1O3Q1OQ1PQ12Q1UQ19Q1:f4O2S1]O1Q1Uf4O1O3Q1OQ1PQ12Q1YQ1]O1Q1Yf4O1O3Q1PQ1VQ1WQ1]O1Q1Wf4O1O3O2O2Q1OQ1PQ12Q1UQ19Q1:f5O2S1^O1Q1Uf5O1O3Q1OQ1PQ12Q1YQ1^O1Q1Yf5O1O3Q1PQ1VQ1WQ1^O1Q1Wf5O1O3O2Q1OQ1PQ1QQ1RQ1DQ1EQ1FQ1FQ1FQ1FQ1GQ19Q1:f6O2S1_O1Q1HQ1JQ1FQ1<Q1>Q1?Q1_Q1:O2Q1BO3Q1@Q1AO1O2O2O2Q1LO2Q1LO2Q1MO2O1Q1_O2S1`O1Q1Rf7O1O3Q1OQ1PQ12Q1UQ1`O1Q1Uf7O1O3Q1PQ1VQ1WQ1`O1Q1Wf7O1O3O2O2f0Q1PQ12Q1UQ19Q1:f7O2O1Q1Uf7O1O3Q1OQ1PQ12Q1YQ19Q1:f8O2S1aO1Q1Yf8O1O3Q1PQ1VQ1WQ1aO1Q1Wf8O1O3O2Q1OQ1PQ12Q1YQ19Q1:f9O2S1bO1Q1Yf9O1O3Q1PQ1VQ1WQ1bO1Q1Wf9O1O3Q1OQ1PQ1QQ1RQ1DQ1EQ1FQ1FQ1FQ1FQ1GQ19Q1:f:O2S1cO1Q1HQ1JQ1FQ1<Q1>Q1?Q1cQ1:O2Q1BO3Q1@Q1AO1O2O2O2Q1LO2Q1LO2Q1MO2O1Q1cO2S1dO1Q1Rf;O1O3Q1OQ1PQ12Q1UQ1dO1Q1Uf;O1O3Q1PQ1VQ1WQ1dO1Q1Wf;O1O3O2O2f0Q1PQ12Q1YQ19Q1:f;O2O1Q1Yf;O1O3Q1PQ1VQ1WQ19Q1:f<O2O1Q1Wf<O1O3Q11Q1QQ1Rf=O1Q1QQ1OQ1PQ1Qf0Q1Rf?O1O3Q1OQ1PQ12Q1UQ19Q1:f>O2S1eO1Q1Uf?O1O3Q1PQ1VQ1WQ1eO1Q1Wf?O1O3S1fO2O2i251zpB0125Q11Q12Q1Uf=O1Q12Q1OQ1PQ1QQ1Rf>O1Q1Rf?O1O3S1gQ1OQ1PQ12f0Q1Uf?O1O3Q1fO2O2pB0125Q11Q1VQ1Wf=O1Q1VQ1OQ1gQ1OQ1PQ12Q1Uf>O1Q1Uf?O1O3Q1PQ1Vf0Q1Wf?O1O3O2O2i261bpB0126g00WES1hQ1PQ1QQ1Rf=O1Q1Rf>O1O3Q1OQ1PQ12Q1Uf=O1Q1Uf>O1O3S1iQ1PQ1VQ1Wf=O1Q1Wf>O1O3S1jO2g00W`S1kQ1QQ1Rf>O1O2Q1hQ1iQ1jQ1kQ12Q1Uf>O1O2Q1kQ1VQ1Wf>O1O2O4O4Q1WQ19Q1:f=O2S1lO1f0O6Q1UQ1lO1f5O6Q1RQ1lO1f9O6i272F4pB0127i282_HpB0128f1f0O2n2001000010121000000i291HpB0129i2:2F2pB012:f1f0O2n2001000010121000000pB0129i2;2F1pB012;f1f0O2n2001000010121000000i2<1apB212<pB2122Q1OQ1PQ1QQ1RQ1SQ12Q10Q1CQ12Q10Q1<Q1>Q1?Q19Q1:Q1XO2S1mQ1:O2Q1BO3S1nQ1DQ1EQ1FQ1FQ1FQ1FQ1GQ1mO1Q1HQ1JQ1FQ1nQ1@Q1AO1O2O2O2Q1LO2Q1LO2Q1MO2O1Q1mO2O4O3S1oO1Q1Rf0O1O3Q1OQ1PQ12Q1UQ1oO1Q1Uf0O1O3Q1PQ1VQ1WQ1oO1Q1Wf0O1O3O2O2eQ1OQ1PQ1QQ1RQ1SQ12Q10Q1NO3S1pO1Q1Rf0O1O3Q1OQ1PQ12Q1UQ1pO1Q1Uf0O1O3Q1PQ1VQ1WQ1pO1Q1Wf0O1O3O2O2eg00X:f0O1g00Yaf0O1O6i2=2tspB012=o").
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Frames                                                                *)
(* ------------------------------------------------------------------------- *)

(** Every S5 field [geom_rel] and [lz_rel] read (except the array length of
    [pending_buf]). *)
Definition gl_view (s : DS.deflate_state) :=
  (DS.ds_level s, DS.ds_strategy s, DS.ds_w_bits s, DS.ds_w_size s, DS.ds_w_mask s,
   DS.ds_hash_bits s, DS.ds_hash_size s, DS.ds_hash_mask s, DS.ds_hash_shift s, DS.ds_lit_bufsize s,
   (DS.ds_pending_buf_size s, DS.ds_sym_end s, DS.ds_good_match s, DS.ds_max_lazy_match s, DS.ds_nice_match s,
    DS.ds_max_chain_length s, DS.ds_status s, DS.ds_wrap s, DS.ds_last_flush s),
   (DS.ds_window s, DS.ds_prev s, DS.ds_head s, DS.ds_window_size s, DS.ds_ins_h s, DS.ds_block_start s,
    DS.ds_match_length s, DS.ds_prev_match s, DS.ds_match_available s, DS.ds_strstart s),
   (DS.ds_match_start s, DS.ds_lookahead s, DS.ds_prev_length s, DS.ds_insert s, DS.ds_high_water s)).

Lemma keeps_gl : FBM.keeps gl_view true true.
Proof.
  constructor; intros; try match goal with t : DS.tree_id |- _ => destruct t end;
    match goal with s : DS.deflate_state |- _ => destruct s; reflexivity end.
Qed.

Lemma gl_X0 : forall s, gl_view (FBM.tfb_X0 s) = gl_view s.
Proof. intros s. unfold FBM.tfb_X0. destruct (_ && _); [destruct s; reflexivity | reflexivity]. Qed.

Lemma gl_rel : forall s s' t t', gl_view s' = gl_view s ->
  arr_len (DS.ds_pending_buf s') = arr_len (DS.ds_pending_buf s) ->
  RD.d_cfg t' = RD.d_cfg t -> RD.d_status t' = RD.d_status t -> RD.d_wrap t' = RD.d_wrap t ->
  RD.d_lastflush t' = RD.d_lastflush t -> RD.d_ls t' = RD.d_ls t ->
  geom_rel s t -> lz_rel s t -> geom_rel s' t' /\ lz_rel s' t'.
Proof.
  intros s s' t t' E L C1 C2 C3 C4 C5 G Z. unfold gl_view in E. injection E. intros.
  unfold geom_rel, lz_rel in *. cbv zeta in *. rewrite C1, C2, C3, C4, C5, L.
  repeat match goal with H : ?f s' = ?f s |- _ => rewrite H; clear H end.
  split; assumption.
Qed.

Lemma nbw_set_strm : forall s c, nbw (DS.set_strm s c) = nbw s.
Proof. ltac2:(KReplay.run1 (kr_t_BrFbKit ()) [] "p%1p%2p'2g00[Gg00]0g001OS10g002MS11g00^QS12f1O1Q11g00KQS13g001mS14Q14Q14Q14Q14Q14Q14Q14Q14g00`1S15Q15O2S16Q15O2S17Q15O2S18Q15O2S19Q15O2S1:Q15O2S1;Q15O2S1<Q15O2S1=Q14Q14Q14Q14Q14Q14Q14Q11Q11O2S1>Q11O2S1?Q11O2S1@Q11O2S1AQ11O2S1BQ11O2S1CQ11O2S1DO2S1Eg00CnS1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1FQ15Q15g00aDS1Gg00bmS1Hf2f1O2S1IO1S1Jg00dOS1KQ1IO1O4S1Lg00f8S1MQ1IO1O4S1Ng00gaS1OQ1IO1O4S1Pg00iJS1QQ1IO1O4S1Rg00k1S1SQ1IO1O4S1Tg00lXS1UQ1IO1O4S1Vg00n=S1WQ1IO1O4S1Xg00o^S1YQ1IO1O4S1ZQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11g011@S1[Q1IO1S1\g012gS1]Q1IO1O4S1^g014NS1_Q1IO1O4S1`g0166S1aQ1IO1O4S1bg017[S1cQ1IO1O4S1dg019@S1eQ1IO1O4S1fg01:dS1gQ1IO1O4f0O4O4Q1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1FQ15Q15Q1Gf2O1Q1Kf2O1O4Q1Mf2O1O4Q1Of2O1O4Q1Qf2O1O4Q1Sf2O1O4Q1Uf2O1O4Q1Wf2O1O4Q1Yf2O1O4Q1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11Q1[f2O1Q1]f2O1O4Q1_f2O1O4Q1af2O1O4Q1cf2O1O4Q1ef2O1O4Q1gf2O1O4g01<KS1hf2O1O4O4S1iO3i201zpB0120Q10Q11g01=oS1jf1O1Q11Q13Q1EQ1FQ1=Q1DQ1ZQ1FQ1CQ11Q1FQ1BQ11Q1ff0O4Q12f2O1O4O4Q1iO3pB0120Q10Q11g01?RS1kf1O1Q11Q13Q1EQ1FQ1=Q1DQ1ZQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1df0O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q15g01A2S1lf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1Xf0O4Q1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1dQ1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3i211apB0121Q10Q11g01BPS1mf1O1Q11Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1XQ1lf2O1O4S1nQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1bf0O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q11g01D1S1of1O1Q11Q13Q1EQ1FQ1=Q1DQ1nQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1`f0O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q15g01ERS1pf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1Vf0O4Q1lf2O1O4Q1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1`Q1of2O1O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4S1qO4Q1iO3pB0121Q10Q15g01FoS1rf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1Tf0O4Q1pf2O1O4Q1lf2O1O4Q1qO4Q1iO3pB0121Q10Q11g01HPS1sf1O1Q11Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1TQ1rf2O1O4Q1pf2O1O4Q1lf2O1O4S1tQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1^f0O4Q1of2O1O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q11g01J4S1uf1O1Q11Q13Q1EQ1FQ1=Q1DQ1tQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11Q1\f0O4Q1sf2O1O4Q1of2O1O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q11g01KWS1vf1O1Q11Q13Q1EQ1FQ1=Q1DQ1tQ1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11f0Q1uf2O1O4Q1sf2O1O4Q1of2O1O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4O4Q1iO3pB0120Q10Q15g01M:S1wf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1Rf0O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11Q1vf2O1Q1uf2O1O4Q1sf2O1O4Q1of2O1O4Q1mf2O1O4Q1kf2O1O4Q1jf2O1O4Q12f2O1O4S1xO4Q1iO3pB0121Q10Q15g01N]S1yf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1Pf0O4Q1wf2O1O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1xO4Q1iO3pB0121Q10Q15g01P@S1zf1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1Nf0O4Q1yf2O1O4Q1wf2O1O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1xO4Q1iO3pB0121Q10Q15g01QeS1{f1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1Lf0O4Q1zf2O1O4Q1yf2O1O4Q1wf2O1O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1xO4Q1iO3pB0121Q10Q15g01SJS1|f1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1FQ15Q15Q1Jf0O4Q1{f2O1O4Q1zf2O1O4Q1yf2O1O4Q1wf2O1O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1xO4Q1iO3pB0121Q10Q15g01ToS1}f1O1Q15Q13Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1FQ15Q15f0Q1|f2O1O4Q1{f2O1O4Q1zf2O1O4Q1yf2O1O4Q1wf2O1O4Q1rf2O1O4Q1pf2O1O4Q1lf2O1O4Q1xO4Q1iO3pB0121g00W`Q1EQ1FQ1=Q1DQ1FQ1<Q15Q1FQ1;Q15Q1FQ1:Q15Q1FQ19Q15Q1FQ18Q15Q1FQ17Q15Q1FQ16Q15Q1FQ15Q15Q1Gf1O1Q1Kf1O1O4Q1Mf1O1O4Q1Of1O1O4Q1Qf1O1O4Q1Sf1O1O4Q1Uf1O1O4Q1Wf1O1O4Q1Yf1O1O4Q1FQ1CQ11Q1FQ1BQ11Q1FQ1AQ11Q1FQ1@Q11Q1FQ1?Q11Q1FQ1>Q11Q1FQ11Q11Q1[f1O1Q1]f1O1O4Q1_f1O1O4Q1af1O1O4Q1cf1O1O4Q1ef1O1O4Q1gf1O1O4Q1hf1O1O4O4O2Q1}g01VTf1f0O2S1~O1g01X2f1f0O2O6Q1|Q1~O1g01Ybf1f0O2O6Q1{Q1~O1g01[Rf1f0O2O6Q1zQ1~O1g01]Bf1f0O2O6Q1yQ1~O1g01_2f1f0O2O6Q1wQ1~O1g01``f1f0O2O6Q1vQ1~O1g01bNf1f0O2O6Q1uQ1~O1g01d<f1f0O2O6Q1sQ1~O1g01ejf1f0O2O6Q1rQ1~O1g01gYf1f0O2O6Q1pQ1~O1g01iEf1f0O2O6Q1oQ1~O1g01jmf1f0O2O6Q1mQ1~O1g01lYf1f0O2O6Q1lQ1~O1g01nEf1f0O2O6Q1kQ1~O1g01onf1f0O2O6Q1jQ1~O1g021Yf1f0O2O6Q12Q1~O1g023Gf1f0O2O6Q13Q1Eg0252S20Q1Hf1f0O2O1Q20f1O1O3ei221cpB0122i231spB0123o").
Qed.

Lemma nbw_X0 : forall s, nbw (FBM.tfb_X0 s) = nbw s.
Proof. intros s. unfold FBM.tfb_X0. destruct (_ && _); [apply nbw_set_strm | reflexivity]. Qed.

Lemma nbw_dyn : forall a b, nbw a = nbw b ->
  DS.ds_dyn_ltree_fc a = DS.ds_dyn_ltree_fc b /\ DS.ds_dyn_ltree_dl a = DS.ds_dyn_ltree_dl b
  /\ DS.ds_dyn_dtree_fc a = DS.ds_dyn_dtree_fc b /\ DS.ds_dyn_dtree_dl a = DS.ds_dyn_dtree_dl b
  /\ DS.ds_l_max_code a = DS.ds_l_max_code b /\ DS.ds_d_max_code a = DS.ds_d_max_code b.
Proof. intros a b E. unfold nbw in E. injection E. intros. repeat split; assumption. Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Room for a block body                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma cb_from_lens : forall s0 lfc ldl dfc ddl n j,
  (forall k, j <= k < j + Z.of_nat n -> 0 <= arr_get ldl (DO.sym_lcode s0 k) <= 15) ->
  (forall k, j <= k < j + Z.of_nat n -> DO.sym_isdist s0 k = true -> 0 <= arr_get ddl (DO.sym_dcode s0 k) <= 15) ->
  Forall (fun c => 0 <= snd c <= 16) (OvKit.cb_calls_from s0 lfc ldl dfc ddl j n).
Proof.
  induction n as [|n IH]; intros j HL HD; cbn [OvKit.cb_calls_from]; [constructor|].
  apply Forall_app. split.
  - apply E4.sym_calls_lens; [apply HL; lia | intros; apply HD; [lia | assumption]].
  - apply IH; intros k Hk; [apply HL; lia | intros; apply HD; [lia | assumption]].
Qed.

(** S5's room for the whole body from its final bit position. *)
Lemma cb_all_ok : forall y s0 lfc ldl dfc ddl N PBL,
  0 <= N -> 0 <= DS.ds_bi_valid y <= 16 ->
  (forall j, 0 <= j < N -> 0 <= arr_get ldl (DO.sym_lcode s0 j) <= 15) ->
  (forall j, 0 <= j < N -> DO.sym_isdist s0 j = true -> 0 <= arr_get ddl (DO.sym_dcode s0 j) <= 15) ->
  0 <= arr_get ldl DS.END_BLOCK <= 16 ->
  DO.ov_W (SM.sbs_run y (OvKit.cb_all s0 lfc ldl dfc ddl N)) <= 8 * PBL ->
  SM.sbs_ok PBL y (OvKit.cb_all s0 lfc ldl dfc ddl N).
Proof.
  intros y s0 lfc ldl dfc ddl N PBL HN Hb HL HD HE HW.
  apply E1.sbs_ok_of_bound; [exact Hb | | rewrite <- E1.sbs_W; exact HW].
  unfold OvKit.cb_all, OvKit.cb_calls. apply Forall_app. split.
  - apply cb_from_lens; intros k Hk; [apply HL; lia | intros; apply HD; [lia | assumption]].
  - repeat constructor; cbn [snd]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The dynamic header as [send_all_trees]                                *)
(* ------------------------------------------------------------------------- *)

Lemma hd_sat : forall X6 last mb,
  FB12.hd_calls last X6 mb
  = (4 + last, 3) :: FBM.sat_calls (DT.send_bits X6 (4 + last) 3)
                       (DS.ds_l_max_code X6 + 1) (DS.ds_d_max_code X6 + 1) (mb + 1).
Proof.
  intros X6 last mb. unfold FB12.hd_calls, FBM.sat_calls. cbn [app].
  replace (DS.ds_l_max_code X6 + 1 - 257) with (DS.ds_l_max_code X6 - 256) by lia.
  replace (DS.ds_d_max_code X6 + 1 - 1) with (DS.ds_d_max_code X6) by lia.
  replace (mb + 1 - 4) with (mb - 3) by lia.
  rewrite (FBM.bl_calls_ext X6 (DT.send_bits X6 (4 + last) 3)) by (intros; apply Len_nbw; apply nbw_send_bits).
  reflexivity.
Qed.

Lemma hX13_sat : forall X6 last mb, 0 <= mb <= 18 ->
  E5.hX13 X6 last mb
  = DT.send_all_trees (DT.send_bits X6 (4 + last) 3)
      (DS.ds_l_max_code X6 + 1) (DS.ds_d_max_code X6 + 1) (mb + 1).
Proof.
  intros X6 last mb Hmb. rewrite FBM.send_all_trees_eq by lia.
  unfold E5.hX13, E5.hX12, E5.hX11. rewrite hd_sat. cbn [SM.sbs_run].
  replace (DS.ds_l_max_code X6 + 1 - 1) with (DS.ds_l_max_code X6) by lia.
  replace (DS.ds_d_max_code X6 + 1 - 1) with (DS.ds_d_max_code X6) by lia.
  reflexivity.
Qed.

(** The branches of [tfb_emit] and [rt_emit_bw] as equations over abstract
    states.  Proofs that hold S5's concrete tree-phase state rewrite with
    these: a [change] or [cbn] there may try to convert a subterm such as
    [ds_l_max_code (ov_X6 s)] against a literal and evaluate the whole tree
    phase. *)
Lemma tfb_emit_0 : forall X6 mb buf len last,
  FBM.tfb_emit 0 X6 mb buf len last
  = DT.compress_block (DT.send_bits X6 (Z.shiftl DS.STATIC_TREES 1 + last) 3)
      DS.static_ltree_fc DS.static_ltree_dl DS.static_dtree_fc DS.static_dtree_dl.
Proof. reflexivity. Qed.

Lemma tfb_emit_2 : forall X6 mb buf len last,
  FBM.tfb_emit 2 X6 mb buf len last = DT.tr_stored_block X6 buf len last.
Proof. reflexivity. Qed.

Lemma rt_emit_bw_0 : forall buf sl last mbi s2,
  rt_emit_bw 0 buf sl last mbi s2
  = RT.compress_block (RT.ts_symbuf s2) (RT.ts_symnext s2) RT.static_ltree RT.static_dtree
      (ZBitsOut.bw_send_bits (Z.shiftl DS.STATIC_TREES 1 + last) 3 (RT.ts_bw s2)).
Proof. reflexivity. Qed.

Lemma rt_emit_bw_1 : forall buf sl last mbi s2,
  rt_emit_bw 1 buf sl last mbi s2
  = RT.compress_block (RT.ts_symbuf s2) (RT.ts_symnext s2) (RT.ts_trees s2 RT.TK_L) (RT.ts_trees s2 RT.TK_D)
      (RT.send_all_trees (RT.ts_maxcode s2 RT.TK_L + 1) (RT.ts_maxcode s2 RT.TK_D + 1) (mbi + 1)
         (RT.set_bw (ZBitsOut.bw_send_bits (4 + last) 3 (RT.ts_bw s2)) s2)).
Proof. reflexivity. Qed.

Lemma rt_emit_bw_2 : forall (b : bool) dat sl last mbi s2, b = true ->
  rt_emit_bw 2 (if b then Some dat else None) sl last mbi s2 = RT.ts_bw (RT.tr_stored_block dat sl last s2).
Proof. intros b dat sl last mbi s2 ->. reflexivity. Qed.

Lemma sbs_run_cons : forall s v l r, SM.sbs_run s ((v, l) :: r) = SM.sbs_run (DT.send_bits s v l) r.
Proof. reflexivity. Qed.

Lemma sbs_ok_cons_inv : forall PBL s v l r,
  SM.sbs_ok PBL s ((v, l) :: r) -> SM.sbs_ok PBL (DT.send_bits s v l) r.
Proof. intros PBL s v l r H. exact (proj2 (proj2 H)). Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  The last [bi_windup]                                                  *)
(* ------------------------------------------------------------------------- *)

(** Room only for the bytes it writes (S5's [post_ok] gives exactly this). *)
Lemma br_bi_windup_fin : forall s b, bw_rel s b -> DS.ds_pending_out s = 0 ->
  DS.ds_pending (DT.bi_windup s) <= arr_len (DS.ds_pending_buf s) ->
  bw_rel (DT.bi_windup s) (ZBitsOut.bw_windup b).
Proof.
  ltac2:(KReplay.run1 (kr_t_BrFbKit ()) [] "p%1p%2p'2g00[Gg00PmS10g026SS11f1f0O2g00K6S12g0280S13f2g029OS14f1O1O2Q12g00KQS15g002MS16g02;3S17f2O1g02<VS18f1O1O3Q15Q16g02>:S19f2O1g02?_S1:f1O1O3O2Q15Q16g02AES1;f3O1g02BmS1<O3g02CKS1=g02CgS1>g02EKS1?f4O1O1g02G5S1@Q16g02HLS1Af4O1O2O2Q11Q1?f5O1g02J4S1Bf4O1O2pB1000pB1000f0Q13f4Q14f3O1O2Q12Q15Q16Q17f5O1Q18f4O1O3Q15Q16Q19f5O1Q1:f4O1O3O2Q12Q15Q16Q17f6O1Q18f5O1O3Q15Q16Q19f6O1Q1:f5O1O3Q15Q16Q1;f7O1Q1<O3Q1=Q1>Q1?f8O1O1Q1@Q16Q1Af8O1O2O2Q11Q1?f9O1Q1Bf8O1O2pB1000pB1000f0Q15Q16Q17f8O1Q18f7O1O3Q15Q16Q19f9O1Q1:f8O1O3Q15Q16Q1;f:O1Q1<O3Q1=Q1>Q1?f;O1O1Q1@Q16Q1Af;O1O2O2g02K[S1CQ16Q19f<O1Q16Q11g02L7S1Dg02MYS1Eg02O9S1Fg02OYS1Gg02Q>S1Hg00BkS1Ig00JQS1JQ1JQ1Jg00CIS1KO1O1O1O1S1Lg02Q[S1Mf=O1O2g02S<S1Nf=g02TfS1Of=O1O2Q1FQ1GQ1HQ1<Q1Mf=O1O2g02VES1Pf=Q1Of=O1O2f=n0100000020000n0100000020000S1QQ1<O2S1RQ1<O2S1Sg02WcS1TQ14Q1FQ10Q1HQ1Lf0O2g02YES1UQ18f<O1f<O2Q1FQ10Q1HQ1<f0O2g02ZoS1VQ18f<O1f<O2f<n0100000020000n0100000020000O1Q1<Q1<O3O2i201zpB0120Q1CQ16Q17f<O1Q16Q11Q1SQ1TQ14Q1FQ10Q1HQ1LQ19f=O1O2Q1Uf0f<O2Q1FQ10Q1HQ1<Q19f=O1O2Q1Vf0f<O2f<n0100000020000n0100000020000O1Q1<Q1<O3O2pB0120Q1CQ16g02\XS1WQ1DQ1EQ1FQ1GQ1HQ1LQ1Mf<O1O2Q1Nf<Q1Of<O1O2Q1FQ1GQ1HQ1<Q1Mf<O1O2Q1Pf<Q1Of<O1O2f<n0100000020000n0100000020000Q1<O2S1XQ1<O2S1YO1Q16Q1=f0Q1@Q16Q1Af=O1O2S1ZO2pB0120f0Q1WQ1XO1S1[g02^8Q1XQ1<O2O6Q1=Q1[Q1@Q16Q1Af<O1O2O2Q1CQ16Q1WQ1RO1Q16Q1=f0Q1@Q16Q1Af>O1O2O2pB0120f0Q1WQ1QO1S1\g02_gQ1QQ1<O2O6Q1=Q1\Q1ZO2Q1HQ1LQ19f>O1O2S1]Q1FQ1FQ1=Q1WQ1FQ1Gf0Q1Nf@Q1Of@O1O2S1^Q1FQ1GQ1HQ1<Q1Mf@O1O2Q1Pf@Q1Of@O1O2f@n0100000020000n0100000020000O1Q1@Q16Q1Af@O1O2S1_O2Q12Q13Q1DQ1EQ1FQ1Gf1Q1NfAQ1OfAO1O2Q1FQ1GQ1HQ1<Q1MfAO1O2Q1PfAQ1OfAO1O2S1`fAn0100000020000n0100000020000Q1<O2Q1<O2S1aQ14Q1FQ10f1Q1UQ17fAO1f@O2Q1FQ10Q1HQ1<Q19fAO1O2Q1VQ17fAO1f@O2f@n0100000020000n0100000020000O1O2Q12Q15Q16Q17Q1aO1Q1<O3Q15Q16Q19Q1aO1Q1<O3O2O2i214HfinpB1121f0Q1=Q1WQ1Nf?Q1Of?O1O2O1Q1@Q16Q1Af?O1O2S1bO2Q1CQ16Q1>Q1^O1Q16Q1=f0Q1@Q16Q1AfAO1O2S1cO2pB0120f0g00GOS1dQ1>f@O1Q1IQ1JQ1KO1O1S1eO2S1fg02aTf@Q1Of@O1O2O6Q1=Q1fQ1_O2g02cBfAQ14f@O1Q17fAO1f<g00WES1gQ15Q16Q1;fAO1Q1<O3Q1=Q1dQ1>fAO1Q1eO2Q1cO2Q16g02ddS1hg02eDS1ig02f0g02f\Q16g02gEQ16g02gnQ16g02hOQ1KO1O2g02hmS1jQ16g00?ng00@MS1kO1O2O3Q1jQ16Q1kO2O3g02iVO2g02jBS1lQ1iO1O3g02jbS1mQ1iO1g02kBS1nQ16f1O2g02k`S1oQ16O1g02l>S1pg02lbS1qQ16O1g02mMS1rg02mlS1sQ1sg02nLS1tg02nlS1uQ1qQ16O1Q1rQ1sQ1sQ1tg02oPS1vQ16g030;S1wQ16Q1KO2S1xg030^g031ES1yQ16Q1<O2O4g031hS1zO7S1{g032HS1|Q1sO1Q1{O8g032jQ1qQ16O1Q1tO2S1}g033Lf0f2g00W`S1~Q1Fg034>S20O2Q15Q1Fg034^f0f2O2Q20O3dg035JQ16Q1<f1O3O4S21i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125S22Q16Q15Q16f0Q1<O3Q15Q16f1Q1<O3pB1000pB1125S23f0Q1;fBO1f7O2i267__arithpB2126Q16Q16Q1lQ1iO1Q1mQ1iO1g035iQ16Q1nQ16f2O2f1g036GQ16O1O4S24Q1oQ16O1Q1pQ1qQ16O1Q1rQ1sQ1sQ1tQ1uQ1qQ16O1Q1rQ1sQ1sQ1tQ1vQ16g036eS25Q16Q1xQ1yQ16Q1eO2O3g037HS26Q1wQ16Q1JQ1KO1O2S27O4Q1zO7S28Q1|Q1sO1Q28O8Q1}Q21pB2122pB2123pB2124pB0125i274__x2pB0127Q16Q16Q1=Q1df0Q1eO2f1O2Q1=Q1df1Q1eO2f2O2pB1000pB1125pB1127f0Q1@Q16Q1AfBO1O2S29Q1>fBO1f1O3pB2126O4O5Q12Q13g037oS2:fAQ17fAO1O2S2;g039GS2<Q16Q14f@O1Q1hQ16g039dS2=Q17fAO1O1Q1hQ16Q2=g03;@S2>g03;`S2?Q17fAO1O1Q1LO2O1Q1lQ16O1O3O3O3O2Q12Q15Q16Q1OQ2;O1Q1OfAO1O3Q12Q15Q16Q1MQ2;O1Q1MfAO1O3Q12Q15Q16g03==S2@Q2;O1Q2@fAO1O3Q12Q15Q16Q1@Q16g03>aS2AQ2;O1O2Q1@Q16Q2AfAO1O2O3Q15g03@ES2Bg03AbS2CQ2;O1Q2CfAO1O3O2O2O2O2O2Q12Q13Q2:fBQ17fBO1O2S2DQ2<Q16Q14fAO1Q1hQ16Q2=Q17fBO1O1Q1hQ16Q2=Q2>Q2?Q17fBO1O1Q1LO2O1Q1lQ16O1O3O3O3O2Q12Q15Q16Q1OQ2DO1Q1OfBO1O3Q12Q15Q16Q1MQ2DO1Q1MfBO1O3Q12Q15Q16Q2@Q2DO1Q2@fBO1O3Q12Q15Q16Q1@Q16Q2AQ2DO1O2Q1@Q16Q2AfBO1O2O3Q15Q2BQ2CQ2DO1Q2CfBO1O3O2O2O2O2Q12Q13Q1DQ1EQ1NfCQ1OfCO1O2Q1<O2Q1<O2S2EQ14Q1UQ17fCO1fBO2O1O2Q12Q15Q16Q17Q2EO1Q1<O3Q15Q16Q19Q2EO1Q1<O3O2O2f0Q13Q2:fDQ17fDO1O2Q2<Q16Q14fCO1Q1hQ16Q2=Q17fDO1O1S2FQ1hQ16Q2=Q2>Q2?Q17fDO1O1Q1LO2O1Q1lQ16O1O3O3O3O2Q12Q15Q16Q1OQ2:fEQ17fEO1O2S2GO1Q1OfEO1O3Q12Q15Q16Q1MQ2GO1Q1MfEO1O3Q12Q15Q16Q2@Q2GO1Q2@fEO1O3Q12Q15Q16Q1@Q16Q2AQ2GO1O2Q1@Q16Q2AfEO1O2O3Q15Q2BQ2CQ2GO1Q2CfEO1O3O2O2O2O2g001OQ1mQ16O1Q2<Q16Q14fEO1Q1hQ16Q2=Q17fFO1O1S2HQ1hQ16Q2=Q2>Q2?Q17fFO1O1Q1LO2O1Q1lQ16O1O3O3O3S2IQ1mQ16O1Q12Q13Q1DQ1EQ1NfGQ1OfGO1O2Q1<O2Q1<O2S2Jf0O2Q12Q15Q16Q17Q2JO1Q1<O3Q15Q16Q19Q2JO1Q1<O3O2O2i281lpB0128Q1gQ13Q1DQ1EQ1NfFQ1OfFO1O2Q1<O2Q1<O2S2KQ2IO2Q12Q15Q16Q17Q2KO1Q1<O3S2LQ15Q16Q19Q2KO1Q1<O3S2MO2f1Q1gQ2LQ2MQ1~Q16Q1<O2S2NQ2NO4O4Q14Q1UQ17fFO1fEO2O1g03C?Q17fFO1fEO2O6i292_HpB0129i2:3Hp2pB012:f1f0O2n2011000000121000000i2;1apB212;pB2121pB0121Q1=Q1WQ1FQ1GQ1HQ1<Q1Mf?O1O2Q1Pf?Q1Of?O1O2f?n0100000020000O1Q1bO2Q1HQ1<Q19f@O1O2Q1FQ1FQ1=Q1WQ1FQ1Gf0Q1PfBQ1OfBO1O2fBn0100000020000O1Q29O2Q12Q13Q1DQ1EQ1FQ1Gf1Q1PfCQ1OfCO1O2fCn0100000020000Q1<O2Q1<O2S2OQ14Q1FQ10f1Q1VQ17fCO1fBO2fBn0100000020000O1O2Q12Q15Q16Q17Q2OO1Q1<O3Q15Q16Q19Q2OO1Q1<O3O2O2pB1121f0Q1=Q1WQ1`O1Q1cO2Q1CQ16Q1>g03DmfBQ1OfBO1O2O1Q16Q1=f0Q1@Q16Q1AfCO1O2S2PO2pB0120f0Q1dQ1>fBO1Q1IQ1KO1O2S2Qg03FOfBQ1OfBO1O2O6Q1=Q2QQ29O2g03H<fCQ14fBO1Q17fCO1f>Q1gQ15Q16Q1;fCO1Q1<O3Q1=Q1dQ1>fCO1Q1IQ1KO1O2Q2PO2Q22Q23f0Q1;fDO1f9O2pB2126Q16Q16Q1lQ1iO1Q1mQ1iO1Q24Q1oQ16O1Q1pQ1qQ16O1Q1rQ1sQ1sQ1tQ1uQ1qQ16O1Q1rQ1sQ1sQ1tQ1vQ16Q25Q16Q1xQ1yQ16Q1IQ1KO1O2O3Q26Q27O4Q1zO7S2RQ1|Q1sO1Q2RO8Q1}Q21pB2122pB2123pB2124pB0125pB0127Q16Q16Q1=Q1df0Q1IQ1KO1O2f1O2Q1=Q1df1Q1IQ1KO1O2f2O2pB1000pB1125pB1127f0Q1@Q16Q1AfDO1O2Q1>fDO1f1O3pB2126O4O5Q12Q13Q1PfCQ17fCO1O2S2SQ2<Q16Q14fBO1Q1hQ16Q2=Q17fCO1O1Q1lQ16O1O3O3O2Q12Q15Q16Q1OQ2SO1Q1OfCO1O3Q12Q15Q16Q1MQ2SO1Q1MfCO1O3Q12Q15Q16Q2@Q2SO1Q2@fCO1O3Q12Q15Q16Q1@Q16Q2AQ2SO1O2Q1@Q16Q2AfCO1O2O3Q12Q15Q16Q1WQ2SO1Q1dQ1WfCO1Q1IQ1KO1O2O3Q15Q2BQ2CQ2SO1Q2CfCO1O3O2O2O2O2O2O2Q12Q13Q1PfDQ17fDO1O2S2TQ2<Q16Q14fCO1Q1hQ16Q2FQ1lQ16O1O3O3O2Q12Q15Q16Q1OQ2TO1Q1OfDO1O3Q12Q15Q16Q1MQ2TO1Q1MfDO1O3Q12Q15Q16Q2@Q2TO1Q2@fDO1O3Q12Q15Q16Q1@Q16Q2AQ2TO1O2Q1@Q16Q2AfDO1O2O3Q12Q15Q16Q1WQ2TO1Q1dQ1WfDO1Q1IQ1KO1O2O3Q15Q2BQ2CQ2TO1Q2CfDO1O3O2O2O2O2O2Q12Q13Q1DQ1EQ1PfEQ1OfEO1O2Q1<O2Q1<O2S2UQ14Q1VQ17fEO1fDO2O1O2Q12Q15Q16Q17Q2UO1Q1<O3Q15Q16Q19Q2UO1Q1<O3O2O2f0Q13Q1PfFQ17fFO1O2Q2<Q16Q14fEO1Q1hQ16Q2HQ1lQ16O1O3O3O2Q12Q15Q16Q1OQ1PfGQ17fGO1O2S2VO1Q1OfGO1O3Q12Q15Q16Q1MQ2VO1Q1MfGO1O3Q12Q15Q16Q2@Q2VO1Q2@fGO1O3Q12Q15Q16Q1@Q16Q2AQ2VO1O2Q1@Q16Q2AfGO1O2O3Q12Q15Q16Q1WQ2VO1Q1dQ1WfGO1Q1IQ1KO1O2O3Q15Q2BQ2CQ2VO1Q2CfGO1O3O2O2O2O2O2Q1gQ13Q1DQ1EQ1PfHQ1OfHO1O2Q1<O2Q1<O2S2WQ2<Q16Q14fGO1Q1hQ16Q2=Q17fHO1O1Q1lQ16O1O3O3O2Q12Q15Q16Q17Q2WO1Q1<O3S2XQ15Q16Q19Q2WO1Q1<O3S2YO2S2Zf1Q1gQ2XQ2YQ2NQ2NO4O4Q12Q13Q2WQ14Q1VQ17fHO1fGO2O1O2Q2ZO2epB0129pB012:f1f0O2n2011000000121000000pB212;pB2121pB0121Q1=Q1WfAO1Q1cO2Q1gQ13Q1DQ1EfBQ1<O2Q1<O2S2[Q14fAO1O2Q12Q15Q16Q17Q2[O1Q1<O3S2\Q15Q16Q19Q2[O1Q1<O3S2]O2f=Q1gQ2\Q2]Q2NQ2NO4O4pB0121i2<1bn0112<01020101i2=2b0pB212=f0O1pB0121n0112<01020101pB212=f0O1Q12Q13Q1DQ1EQ1FQ1GQ1HQ1LQ1Mf>O1O2Q1Nf>Q1Of>O1O2Q1FQ1GQ1HQ1<Q1Mf>O1O2Q1Pf>Q1Of>O1O2f>n0100000020000n0100000020000Q1<O2Q1<O2S2^Q14Q1TQ14Q1FQ10Q1]Q1UQ17f>O1f=O2Q1FQ10Q1HQ1<Q19f>O1O2Q1VQ17f>O1f=O2f=n0100000020000n0100000020000O1Q1<Q1<O3S2_O1O2Q12Q15Q16Q17Q2^O1Q18Q2_O1O3Q15Q16Q19Q2^O1Q1:Q2_O1O3O2O2eQ11Q2^Q2_O2epB2121pB2121Q18f;O1f3O6Q1:f;O1f2O6Q11Q1YQ1TQ14Q1FQ10Q1HQ1LQ1:f;O1O2Q1UQ18f;O1f;O2Q1FQ10Q1HQ1<Q1:f;O1O2Q1VQ18f;O1f;O2f;n0100000020000n0100000020000O1Q1<Q1<O3O2eQ11Q1YQ1Bf;O1O2eQ11Q1?f<O1Q1Bf;O1O2epB0121i2>3HpopB012>i2?2HvpB012?i2@2HbpB012@f1f0O2n2001000000121000000i2A1HpB012Ai2B2HppB012Bf1f0O2n2001000000121000000pB012ApB012<i2C1spB012Co").
Qed.

(** [init_block] leaves the bit writer alone. *)
Lemma bw_rel_init_block : forall s b, bw_rel s b -> bw_rel (DT.init_block s) b
  /\ DS.ds_pending_out (DT.init_block s) = DS.ds_pending_out s
  /\ arr_len (DS.ds_pending_buf (DT.init_block s)) = arr_len (DS.ds_pending_buf s)
  /\ DS.ds_pending (DT.init_block s) = DS.ds_pending s.
Proof.
  intros s b Hb. pose proof (E5.init_block_facts s) as IB.
  unfold bw_rel, pend_rel in *.
  rewrite (E5.ib_pb _ _ IB), (E5.ib_pend _ _ IB), (E5.ib_po _ _ IB), (E5.ib_bb _ _ IB), (E5.ib_bv _ _ IB).
  split; [exact Hb | split; [reflexivity | split; reflexivity]].
Qed.

Print Assumptions branch_agree.
Print Assumptions rt_fb_split.
Print Assumptions hX13_sat.
Print Assumptions br_bi_windup_fin.
