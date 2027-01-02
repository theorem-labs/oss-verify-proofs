(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_fill.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_fill.v from live:BOBb/Zg_stoA_fill.v, source md5                                  *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Zg_fw_model.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)









































(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac gU := zstep; gdecide_false.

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

Section FILL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop).

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.
Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ _ _ _ CTX). Qed.

Local Ltac prep DI0 m' :=
  pose proof HGEOM as (LO & SPH & LOS);
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO);
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia);
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR;
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB];
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ &
    Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haG] in RSt;
  pose proof BEL as BEL'; below_openAG BEL'; pose proof IO as IO'; io_openAG IO'; unfold zlength in *;
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia);
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; unfold SHB, K_HIGH_SHADOW_hi in SR;
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs; pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs; pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS;
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity);
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bosegs m') as WM;
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM;
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS; unfold ZG_ZALLOC, ZG_ZFREE in ZS;
  pose proof ST as ST0.

Definition KRD2 (X3 : deflate_state) (have : Z) : Prop := forall x1 x10 x11 x12 x13 x20 x22 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_RD2 Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz have) x26 x27 X3.
Definition KHW2 (X4 : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x20 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_HW2 Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 x25 x26 x27 X4.

Section SLIDE.
Variable X2 : deflate_state.
Hypothesis HV2 : so_inv X2.
Hypothesis WS : ds_w_size X2 = wsG.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X2) < 2^31.
Let have := ds_window_size X2 - ds_strstart X2.

Let Xs := set_block_start (set_strstart X2 (ds_strstart X2 - wsG)) (ds_block_start X2 - wsG).
Let ls := arr_slice (ds_window X2) wsG (ds_strstart X2 - wsG).
Let Xw := set_window Xs (arr_upd (ds_window Xs) 0 ls).
Definition KMC2 : Prop := forall x13 x20 x22 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me e_asan_memcpy Σ c Q (wz STB_MC2_RA) (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (ds_strstart X2 - wsG)) x13
     (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz have) x26 x27 Xs.
Hypothesis KR : (have <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2) = false -> KRD2 X2 have.
Hypothesis KM : (have <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2) = true -> KMC2.

Lemma stoB_fill : forall x1 x10 x12 x13 x20 x22 x25 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_FILL Σ c Q x1 x10 (wz (ds_strstart X2)) x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 x25 x26 x27 X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof (vi_str _ HV2) as Vstr. pose proof (vi_bs _ HV2) as Vbs. pose proof (vi_wsz _ HV2) as Vwsz. rewrite WS in Vstr, Vwsz.
  rewrite WS, Vwsz in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_FILL.

  zstep. ck3. sl. zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. rd_lo4 GA 104%nat. zs. sl. zs. zs.
  replace (2 * wsG - ds_strstart X2) with have by (cbv delta [have]; lia).
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { unfold KRD2, KG in KR. eapply KR; [apply Bool.andb_false_iff; left; apply Z.ltb_ge; cbv delta [have] in K1 |- *; lia| exact DI0]. }

  zstep. sl. zs. zstep. zs. sl. zs. zs.
  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  all: rewrite (P.Z_dkit.signed_wz (ds_block_start X2)) in K2 by lia; rewrite ?(P.Z_dkit.signed_wz wsG) in K2 by lia.
  { unfold KRD2, KG in KR. eapply KR; [apply Bool.andb_false_iff; right; apply Z.leb_gt; rewrite WS; lia| exact DI0]. }
  assert (EC : (have <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2) = true).
  { apply Bool.andb_true_iff. split; [apply Z.ltb_lt; cbv delta [have] in K1 |- *; lia| apply Z.leb_le; rewrite WS; lia]. }

  zstep. sl. zstep. zs. zs. zstep. sl. zs. zs. zstep. zs. zs. zstep. zstep. sl. zs.
  zstep. gF. zstep. zstep. zstep. gU. zstep. zstep. rewrite (Z.mod_small (ds_strstart X2 - wsG)) by lia. zstep. name_mem mC.
  assert (DIs : DI Σ c Xs mC).
  { apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mC Xs ENV0 PR ZSM MU WM WM0); [assumption| exact STK| exact ZSH| | | | exact FR].
    - unfold Xs. split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      clear - GRw GRh GRl GRwa GRha GRla ST0 GA MUf LAY WS Vwsz. destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite WS, Vwsz; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT ROOM MUf IO LO SPH. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold Xs, dout. dsred. apply (dout_agree bosegs m' mC L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    - unfold Xs. dsred. exact ROOM. }
  unfold KMC2, KG in KM. eapply (KM EC). exact DIs.
Qed.

Hypothesis KR2 : KRD2 (sl_fix Xw) (have + wsG).
Hypothesis SS2 : wsG <= ds_strstart X2.
Lemma stoB_slide2b : forall x1 x10 x11 x12 x13 x20 x22 x26 x27,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_MC2_RA Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz have) x26 x27 Xw.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DSTAGs ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (vi_str _ HV2) as Vstr. pose proof (vi_bs _ HV2) as Vbs. pose proof (vi_ins _ HV2) as Vins. pose proof (vi_mat _ HV2) as Vmat. rewrite WS in Vstr, Vins.
  assert (EWs : ds_w_size Xw = wsG) by (unfold Xw, Xs; dsred; exact WS). assert (ESs : ds_strstart Xw = ds_strstart X2 - wsG) by (unfold Xw, Xs; reflexivity).
  assert (EIs : ds_insert Xw = ds_insert X2) by (unfold Xw, Xs; reflexivity). assert (EMs : ds_matches Xw = ds_matches X2) by (unfold Xw, Xs; reflexivity).
  unfold Xw, Xs in GA, GD. dsred_in GA. dsred_in GD. rewrite WS in GA.
  assert (RH : 0 <= have + wsG < 2^31) by (pose proof (vi_wsz _ HV2); cbv delta [have]; lia).
  assert (RHv : 0 <= have <= (2 * wsG)) by (pose proof (vi_wsz _ HV2); cbv delta [have]; lia).
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_MC2_RA. unfold KRD2, KG in KR2.

  assert (LEAF : forall (mv iv : Z) (mB : mem) (F0 : bvmap 5 word) (fc0 : fcsr0) y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y26 y27 y28 y29 y30 y31,
    set_insert (set_matches Xw mv) iv = sl_fix Xw ->
    rw_cells bosegs mB (dl_As L + 5881) (dsD_cells L (set_insert (set_matches Xw mv) iv) hD0 hD1 hD2 hD3 hD4) ->
    munch (deflA_W L wsG hsG lbG rest0 lo r) m' mB -> munch [(dl_As L + 5881, dl_As L + 5968)] m' mB -> wmono bosegs m' mB -> wmono bosegs me mB -> mem_inv bosegs mB ->
    stk bosegs mB lo (bv_unsigned (r_sp r) + -240) -> zsh bosegs mB (dl_S L) 14 ->
    rw_cells bosegs mB (dl_S L) (zs_call_cells haG L (ds_strm X2) zp1 zp2 zp3 zresv) ->
    rw_cells bosegs mB (bv_unsigned (r_sp r) + -240) (stoB_spills L wsG hsG lbG flush ai0 j0 ++ deflA_saved r) ->
    evt bosegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -240)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) y10 y11 y12 y13 y14 y15 y16 y17
                      (wz (gsh (dl_As L))) (wz (gsh (dl_As L + 5952))) (wz (gsh (dl_As L + 152))) y27 (wz (dl_As L + 5952)) y22 (wz SHB) (wz (have + wsG)) y26 y20 y28 y29 y30 y31)
                F0 (wz STB_RD2) fc0 None mB (seg_rom bosegs))).
  { intros mv iv mB F0 fc0. do 20 intro. intros EWd GD' MUw MU' WM' WMt MI' STK' ZSH' ZS' FR'. eapply KR2. rewrite <- EWd.
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mB _ ENV0 PR ZSM MUw WM' WMt MI' STK' ZSH'); [| | | exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; unfold Xw, Xs; dsred; exact ZS'|].
      clear - GRw GRh GRl GRwa GRha GRla ST0 GD' MU' LAY. destruct ST0 as [GA GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MU'.
      constructor; [exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD'| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT ROOM MU' IO LO SPH. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold Xw, Xs, dout in DOUT |- *. dsred. dsred_in DOUT. apply (dout_agree bosegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MU'); [lia| lia| cbn [disjoint_from]; lia].
    - unfold Xw, Xs in ROOM |- *. dsred. dsred_in ROOM. exact ROOM. }
  assert (EDEC : forall mv iv, mv = (if ds_matches X2 <? 2 then ds_matches X2 + 1 else ds_matches X2) -> iv = (if ds_strstart X2 - wsG <? ds_insert X2 then ds_strstart X2 - wsG else ds_insert X2) ->
                 set_insert (set_matches Xw mv) iv = sl_fix Xw).
  { intros mv iv -> ->. unfold sl_fix. cbv delta [Xw Xs]. dsred. destruct (ds_matches X2 <? 2); dsred; destruct (ds_strstart X2 - wsG <? ds_insert X2); dsred; reflexivity. }

  zs. ck3. sl. zs. zstep. zstep. if_cases Km; zify_cond Km; rewrite ?unsigned_lit in Km by lia.
  -
    zs. zstep. sl. zs. zstep. ck3. zs. sl. zs. zstep. zs. sl. zs. zs. zs.
    try rewrite (Z.mod_small have) by lia. try rewrite (P.Z_dkit.bv_swrap32_id (wsG + have)) by lia. try replace (wsG + have) with (have + wsG) by lia.
    zstep. if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit, ?(Z.mod_small (ds_strstart X2 - wsG)) in Ki by lia.
    + name_mem mB. apply (LEAF (ds_matches X2) (ds_insert X2) mB);
        [apply EDEC; [replace (ds_matches X2 <? 2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity| replace (_ <? ds_insert X2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity]
        | unfold Xw, Xs; unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
    + zstep. sl. zs. name_mem mB. apply (LEAF (ds_matches X2) (ds_strstart X2 - wsG) mB);
        [apply EDEC; [replace (ds_matches X2 <? 2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity| replace (_ <? ds_insert X2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity]
        | unfold Xw, Xs; unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
  -
    zstep. sl. zstep. zs. zs.
    zs. zstep. sl. zs. zstep. ck3. zs. sl. zs. zstep. zs. sl. zs. zs. zs.
    try rewrite (Z.mod_small have) by lia. try rewrite (P.Z_dkit.bv_swrap32_id (wsG + have)) by lia. try replace (wsG + have) with (have + wsG) by lia.
    zstep. if_cases Ki; zify_cond Ki; rewrite ?unsigned_lit, ?(Z.mod_small (ds_strstart X2 - wsG)) in Ki by lia.
    + name_mem mB. apply (LEAF (ds_matches X2 + 1) (ds_insert X2) mB);
        [apply EDEC; [replace (ds_matches X2 <? 2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity| replace (_ <? ds_insert X2) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity]
        | unfold Xw, Xs; unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
    + zstep. sl. zs. name_mem mB. apply (LEAF (ds_matches X2 + 1) (ds_strstart X2 - wsG) mB);
        [apply EDEC; [replace (ds_matches X2 <? 2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity| replace (_ <? ds_insert X2) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity]
        | unfold Xw, Xs; unfold dsD_cells; dsred; close_cells GD| exact MU| exact MUf| exact WM| exact WM0| exact MI| exact STK| exact ZSH| exact ZS| exact FR].
Qed.
End SLIDE.
End FILL.
Arguments KMC2 : clear implicits. Arguments KMC2 {ALLOC}.
Arguments KRD2 : clear implicits. Arguments KRD2 {ALLOC}.
Arguments KHW2 : clear implicits. Arguments KHW2 {ALLOC}.
