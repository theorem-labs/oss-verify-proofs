(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_stoA_usedg.v md5                                  *)
(* w5b-carry P4 (          ): W5B/BOBB/Zg_stoA_usedg.v from live:BOBb/Zg_stoA_usedg.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflStored9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_readbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_used.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_stoA_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac dsred_in H :=
  cbn [set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead
       set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size
       set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start
       set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead
       set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match
       set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc
       set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len
       set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len
       set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk
       set_prev_blk set_head_blk set_pending_buf_blk set_strm
       ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead
       ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size
       ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start
       ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
       ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match
       ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc
       ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len
       ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len
       ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk
       ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm
       cset_input cset_next_in cset_avail_in cset_out_rev cset_avail_out cset_total_in cset_total_out
       cset_msg cset_data_type cset_adler
       cs_input cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_msg
       cs_data_type cs_adler
       fst snd] in H.

Lemma st_wupd_supB : forall {wsG hsG lbG : Z} s used, used <> 0 -> ds_w_size s = wsG -> wsG <= used ->
  st_wupd s used
  = set_block_start (set_insert (set_strstart (set_window (set_matches s 2) (arr_upd (ds_window (set_matches s 2)) 0 (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s) - wsG) wsG))) wsG) wsG) wsG.
Proof. intros wsG hsG lbG s used NZ WS US. rewrite (st_wupd_sup s used NZ ltac:(lia)), WS. reflexivity. Qed.

Lemma st_wupd_appB : forall {wsG hsG lbG : Z} s used, used <> 0 -> ds_w_size s = wsG -> used < wsG -> used < ds_window_size s - ds_strstart s ->
  let Wa := set_window s (arr_upd (ds_window s) (ds_strstart s) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s) - used) used)) in
  st_wupd s used
  = set_block_start (set_insert (set_strstart Wa (ds_strstart Wa + used)) (ins_add (ds_insert Wa) used wsG)) (ds_strstart Wa + used).
Proof. intros wsG hsG lbG s used NZ WS UL NA. rewrite (st_wupd_app s used NZ ltac:(lia) NA), WS. reflexivity. Qed.

Lemma st_wupd_slaB : forall {wsG hsG lbG : Z} s used, used <> 0 -> ds_w_size s = wsG -> used < wsG -> ds_window_size s - ds_strstart s <= used ->
  let X1 := set_strstart s (ds_strstart s - wsG) in
  let W := sl_fix (set_window X1 (arr_upd (ds_window X1) 0 (arr_slice (ds_window X1) wsG (ds_strstart s - wsG)))) in
  let Wa := set_window W (arr_upd (ds_window W) (ds_strstart W) (arr_slice (cs_input (ds_strm W)) (cs_next_in (ds_strm W) - used) used)) in
  st_wupd s used
  = set_block_start (set_insert (set_strstart Wa (ds_strstart Wa + used)) (ins_add (ds_insert Wa) used wsG)) (ds_strstart Wa + used).
Proof. intros wsG hsG lbG s used NZ WS UL SL. rewrite (st_wupd_sla s used NZ ltac:(lia) SL), WS. reflexivity. Qed.

Section ASMU.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Hypothesis TIE : Forall (fun b => 0 <= b < 256) inp.
Variable POST : config -> Prop.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -240)).
Local Notation CKs := (CK RT PMc POST).

Lemma CK_evtA : forall Σ ms, evt bosegs (CKs Σ) ms -> CKs Σ ms. Proof. exact (CK_evt RT AF PMc MST POST). Qed.

Lemma asm_used : forall Σ (lz : Z) (XL : deflate_state),
  so_inv XL -> ds_w_size XL = wsG -> cs_input (ds_strm XL) = arr_of_list inp -> 0 <= ai0 < 2^31 -> 0 <= cs_avail_in (ds_strm XL) <= ai0 ->
  ai0 - cs_avail_in (ds_strm XL) <= cs_next_in (ds_strm XL) -> cs_next_in (ds_strm XL) <= zlength inp -> 0 <= lz <= 1 ->
  KLASTT RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me Σ 0 (CKs Σ) lz (st_wupd XL (ai0 - cs_avail_in (ds_strm XL))) ->
  forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
    KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_BREAK Σ 0 (CKs Σ) x1 x10 x11 x12 x13 x18 (wz lz) x21 x22 x25 x26 x27 XL.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros Σ lz XL HV WS INP RAI0 RAIL RUNI RNIL Rlz HK. unfold zlength in RNIL.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_wsz _ HV) as Vwsz. pose proof (vi_ins _ HV) as Vins.
  pose proof (vi_mat _ HV) as Vmat. pose proof (vi_ni _ HV) as Vni. rewrite WS in Vstr, Vwsz, Vins.
  set (used := ai0 - cs_avail_in (ds_strm XL)) in *.
  apply (stoB_used RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL HV WS RAI0 RAIL RUNI RNIL).
  -
    intros E0. cbv delta [used] in HK. rewrite E0, st_wupd_0 in HK. exact HK.
  -
    intros US. unfold KMCS, KG. fold used. intros x13' x22' x25' x26' x27' F fc. intros until m'. intros DI1. apply evt_done.
    replace (wz (dl_Aw L)) with (wz (dl_Aw L + 0)) by (f_equal; lia).
    apply (call_mcwiB (ALLOC := ALLOC) RT AF MCPY Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0
      (set_matches XL 2) STB_MCS_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ _ m'
             0 (cs_next_in (ds_strm XL) - wsG) wsG ltac:(unfold STB_MCS_RA; lia) eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia) DI1).
    intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2 DI2. apply CK_evtA. rewrite <- INP in DI2.
    lazymatch type of DI2 with SINV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X _ => assert (HX : exists W', W' = X) by (eexists; reflexivity) end.
    destruct HX as [Ws EWs]. rewrite <- EWs in DI2.
    apply (stoB_supp2 (ALLOC := ALLOC) RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz Ws ltac:(rewrite
      EWs; cbn [ds_w_size set_window set_matches]; exact WS)); [| exact DI2].
    apply (stoB_uend RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz); [cbn [ds_strstart set_insert set_strstart]; lia|].
    rewrite (@st_wupd_supB wsG hsG lbG XL used ltac:(lia) WS US) in HK. subst Ws.
    exact HK.
  -
    intros UL SLC. unfold KMCL, KG. fold used. intros x13' x22' x25' x26' x27' F fc. intros until m'. intros DI1. apply evt_done.
    apply (call_mcwwB (ALLOC := ALLOC) RT AF MCPY Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0
      (set_strstart XL (ds_strstart XL - wsG)) STB_MCL_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ _ m'
             (ds_strstart XL - wsG) ltac:(unfold STB_MCL_RA; lia) eq_refl ltac:(lia) DI1).
    intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2 DI2. apply CK_evtA.
    lazymatch type of DI2 with SINV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X _ => assert (HX : exists W', W' = X) by (eexists; reflexivity) end.
    destruct HX as [Xw EXw]. rewrite <- EXw in DI2.
    assert (FXw : ds_matches Xw = ds_matches XL /\ ds_insert Xw = ds_insert XL /\ ds_strstart Xw = ds_strstart XL - wsG /\ ds_strm Xw = ds_strm XL /\ ds_w_size Xw = wsG)
      by (rewrite EXw; cbn [ds_matches ds_insert ds_strstart ds_strm ds_w_size set_window set_strstart]; repeat split; first [reflexivity| exact WS]).
    destruct FXw as (F1 & F2 & F3 & F4 & F5). pose proof (sl_fix_facts Xw) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    apply (stoB_slide1b (ALLOC := ALLOC) RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL Xw
      ltac:(rewrite F1; exact Vmat) ltac:(rewrite F2; exact Vins) ltac:(rewrite F3; lia)); [| exact DI2].

    apply (stoB_app RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL (sl_fix Xw)); [lia| rewrite E1, F3; lia| rewrite E3, F4; lia|].
    unfold KMCA, KG. fold used. intros x13'' x22'' x25'' x26'' x27'' F'' fc'' z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 m3 DI3. apply evt_done.
    apply (call_mcwiB (ALLOC := ALLOC) RT AF MCPY Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0 (sl_fix
      Xw) STB_MCA_RA _ _ _ _ _ _ _ F'' fc'' _ _ _ _ _ _ _ _ _ _ _ _ m3
             (ds_strstart (sl_fix Xw)) (cs_next_in (ds_strm (sl_fix Xw)) - used) used
             ltac:(unfold STB_MCA_RA; lia) eq_refl ltac:(rewrite E1, F3; lia) ltac:(lia) ltac:(rewrite E1, F3; lia) ltac:(rewrite E3, F4; lia) ltac:(rewrite E3, F4; unfold zlength; lia) DI3).
    intros G' gc' w0 w1 w2 v3 d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 m4 DI4. apply CK_evtA.
    assert (INPW : cs_input (ds_strm (sl_fix Xw)) = arr_of_list inp) by (rewrite E3, F4; exact INP). rewrite <- INPW in DI4.
    lazymatch type of DI4 with SINV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X _ => assert (HX' : exists W', W' = X) by (eexists; reflexivity) end.
    destruct HX' as [Wa EWa]. rewrite <- EWa in DI4.
    assert (FWa : ds_strstart Wa = ds_strstart XL - wsG /\ ds_insert Wa = ds_insert (sl_fix Xw) /\ ds_w_size Wa = wsG)
      by (rewrite EWa; cbn [ds_strstart ds_insert ds_w_size set_window]; rewrite ?E1, ?E5, ?F3, ?F5; repeat split; reflexivity).
    destruct FWa as (H1 & H2 & H3).
    apply (stoB_app2 (ALLOC := ALLOC) RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL Wa ltac:(lia) H3
      ltac:(rewrite H1; lia)
             ltac:(rewrite H2, E4, F2, F3; destruct (Z.ltb_spec (ds_strstart XL - wsG) (ds_insert XL)); lia)); [| exact DI4].
    apply (stoB_uend RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz); [cbn [ds_strstart set_insert set_strstart]; rewrite H1; lia|].
    rewrite (@st_wupd_slaB wsG hsG lbG XL used ltac:(lia) WS ltac:(lia) SLC) in HK. subst Wa Xw.
    exact HK.
  -
    intros UL NA.
    apply (stoB_app RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL XL); [lia| lia| unfold zlength; lia|].
    unfold KMCA, KG. fold used. intros x13' x22' x25' x26' x27' F fc. intros until m'. intros DI1. apply evt_done.
    apply (call_mcwiB (ALLOC := ALLOC) RT AF MCPY Σ0 PMc L flush ai0 j0 inp rest0 lo r me FDO MST CTX POST Σ 0 XL
      STB_MCA_RA _ _ _ _ _ _ _ F fc _ _ _ _ _ _ _ _ _ _ _ _ m'
             (ds_strstart XL) (cs_next_in (ds_strm XL) - used) used
             ltac:(unfold STB_MCA_RA; lia) eq_refl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold zlength; lia) DI1).
    intros F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m2 DI2. apply CK_evtA. rewrite <- INP in DI2.
    lazymatch type of DI2 with SINV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X _ => assert (HX : exists W', W' = X) by (eexists; reflexivity) end.
    destruct HX as [Wa EWa]. rewrite <- EWa in DI2.
    assert (FWa : ds_strstart Wa = ds_strstart XL /\ ds_insert Wa = ds_insert XL /\ ds_w_size Wa = wsG)
      by (rewrite EWa; cbn [ds_strstart ds_insert ds_w_size set_window]; repeat split; first [reflexivity| exact WS]).
    destruct FWa as (H1 & H2 & H3).
    apply (stoB_app2 (ALLOC := ALLOC) RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz XL Wa ltac:(lia) H3
      ltac:(rewrite H1; lia) ltac:(rewrite H2; lia)); [| exact DI2].
    apply (stoB_uend RT AF Σ0 L flush ai0 j0 inp rest0 lo r me CTX Σ 0 (CKs Σ) lz); [cbn [ds_strstart set_insert set_strstart]; rewrite H1; lia|].
    rewrite (@st_wupd_appB wsG hsG lbG XL used ltac:(lia) WS ltac:(lia) NA) in HK. subst Wa.
    exact HK.
Qed.
End ASMU.
