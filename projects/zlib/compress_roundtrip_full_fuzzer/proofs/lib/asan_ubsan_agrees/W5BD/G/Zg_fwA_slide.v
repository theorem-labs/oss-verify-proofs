(* W5BD clone (                         ,                       ): W5BR/G/Zg_fwA_slide.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fwA_slide.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fwA_slide.v from live:BOBB/Zg_fwA_slide.v, source md5                                  *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_slide.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_fw_read.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_w0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_sloop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_slide.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Local Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Local Definition fws_hideP (P : Prop) : Prop := P.
Local Ltac hide H := lazymatch type of H with ?T => change T with (fws_hideP T) in H end.
Local Ltac unhide4 A B C D := pose proof A as UH1; pose proof B as UH2; pose proof C as UH3; pose proof D as UH4; unfold fws_hideP in UH1, UH2, UH3, UH4.
Local Ltac gside3 GEO S1 S2 S3 :=
  let G1 := fresh "GS" in let G2 := fresh "GS" in let G3 := fresh "GS" in
  pose proof S1 as G1; pose proof S2 as G2; pose proof S3 as G3; unfold fws_hideP in G1, G2, G3; clear - G1 G2 G3 GEO; cbn [disjoint_from]; slia.

(* r41: P.Z_fw_slide.ms_mach at the slide amount WS *)
Lemma ms_machG : forall WS v, le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz v)) - WS))) = le4 (wz (wrap32 (v - WS))).
Proof.
  intros WS v. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.

Local Ltac tr_groupsBf MUf GEO Ssh Ssp Ssw Swh Swp Ssb Shb Spb :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | gside3 GEO Ssh Ssp Ssp ]
      | H : dwinGs ?sg ma ?L ?s ?zG |- _ => apply (@dwinGs_munch sg ma mb L s zG W) in H; [ | exact MUf | first [slia | geo_facts; lia] | gside3 GEO Ssw Swh Swp ]
      | H : dpendGs ?sg ma ?L ?s ?zG |- _ => apply (@dpendGs_munch sg ma mb L s zG W) in H; [ | exact MUf | first [slia | geo_facts; lia] | gside3 GEO Ssb Shb Spb ]
      end
  end.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bosegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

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
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pg := match goal with |- ?g => idtac g end.

Section SLD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (inp : list Z) (nout lo sp : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp tp : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG d.
Let more := P.Z_fw_model.fw_more0 d.

Lemma DG_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma DG_INp : In (dl_Ap L, (2 * wsG)) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma DG_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Hypothesis BS : - 2 ^ 62 <= ds_block_start d < 2 ^ 62.

Lemma fwA_wS2g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (mb : mem) (v8 v16 v24 : word)
    (zp1 zp2 zp3 : list byte) (zresv : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  DSTAGs haI bosegs mb L (set_window d (arr_blit (ds_window d) 0 (ds_window d) wsG (wsG - more))) wsG hsG lbG ->
  rw_cells bosegs mb (sp + -288) ((fwA_slots L wsG hsG lbG v8 v16 v24 (C8 (wz more))) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  rw_cells bosegs mb S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bosegs mb S 14 ->
  mem_inv bosegs mb -> stk bosegs mb lo (sp + -288) -> (wsG + (wsG - 262)) <= ds_strstart d ->
  evt bosegs (fun ms => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (mkR (wz (dl_As L + 172)) (wz (sp + -288)) gp tp y5 y6 y7 (wz 3) (wz (dl_As L + 180)) (wz wsG) y11 y12 y13 y14 (wz (more + wsG)) y16 y17
                   (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (dl_As L + 180)) (wz (Z.shiftr (dl_As L + 5932) 3))
                   (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) y28 y29 y30 y31)
              F (wz FW_READ) fc None m' (seg_rom bosegs)
      /\ munch (fw_W L wsG hsG lbG lo sp) mb m' /\ wmono bosegs mb m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (sp + -288)
      /\ DSTAGs haI bosegs m' L (fw_slide d wsG more) wsG hsG lbG
      /\ rw_cells bosegs m' (sp + -288) ((fwA_slots L wsG hsG lbG v8 v16 v24 (C8 (wz more))) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0)
      /\ rw_cells bosegs m' S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh bosegs m' S 14)
    (MS (mkR (wz FW_SLIDE_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz 3) (wz wsG) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (Z.shiftr (dl_As L + 120) 3)) (wz (dl_As L + 5932)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (dl_As L + 180)) (wz (Z.shiftr (dl_As L + 5932) 3))
             (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz FW_SLIDE_RA) fc None mb (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FW BS GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until ra0. intros AMb ST FRL ZS ZSH MI STK SS. unfold FW_SLIDE_RA, FW_READ, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw _ Wai _ _ _ _ _ _ Wpb Whb _].
  assert (Rm : 0 <= more <= 262) by (subst more; unfold P.Z_fw_model.fw_more0; lia).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_sh _ _ _ _ _ LAY) as SEPh. pose proof (lag_sp _ _ _ _ _ LAY) as SEPp.
  pose proof (lag_Sh _ _ _ _ _ LAY) as SEP2. pose proof (lag_Sp _ _ _ _ _ LAY) as SEP3. pose proof (lag_zh _ _ _ _ _ LAY) as SEP5. pose proof (lag_zp _ _ _ _ _ LAY) as SEP6.
  pose proof (lag_ph _ _ _ _ _ LAY) as SEP7. pose proof (lag_sw _ _ _ _ _ LAY) as SEP8. pose proof (lag_wh _ _ _ _ _ LAY) as SEP9. pose proof (lag_wp _ _ _ _ _ LAY) as SEP10.
  unfold apart, sh_apart in SEP1, SEP4, SEPh, SEPp, SEP2, SEP3, SEP5, SEP6, SEP7, SEP8, SEP9, SEP10.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_hb _ _ _ _ _ LAY) as SEPhb. pose proof (lag_pb _ _ _ _ _ LAY) as SEPpb. unfold apart in SEPsb, SEPhb, SEPpb.
  assert (GEO : dl_As L + 5968 <= lo /\ dl_Aw L + (2 * wsG) <= lo /\ dl_Ap L + (2 * wsG) <= lo /\ dl_Ah L + 2 * hsG <= lo /\ dl_Ab L + 4 * lbG <= lo /\ dl_S L + 112 <= lo
                /\ lo + 512 <= sp /\ sp + 16 <= 2^47 /\ 0 < dl_As L /\ 0 < dl_Aw L /\ 0 < dl_Ap L /\ 0 < dl_Ah L /\ 0 < dl_Ab L /\ 0 < dl_S L /\ 0 <= lo) by lia.
  hide SEP1. hide SEP4. hide SEPh. hide SEPp. hide SEP2. hide SEP3. hide SEP5. hide SEP6. hide SEP7. hide SEP8. hide SEP9. hide SEP10. hide SEPsb. hide SEPhb. hide SEPpb.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof DG_INs as INs. pose proof DG_INh as INh. pose proof DG_INp as INp.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  pose proof (munch_refl (fw_W L wsG hsG lbG lo sp) mb) as MU. pose proof (wmono_refl bosegs mb) as WM. unfold fw_W in MU, AMb |- *.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  open_DSTAGs ST. open_A GA. open_D GD. dsred_in GA. dsred_in GD.
  open_u16Gs Ghead. dsred_in Ghead. open_u16Gs Gprev. dsred_in Gprev.
  pose proof (av16_zlength (ds_head d) hsG ltac:(lia)) as L16h. pose proof (av16_zlength (ds_prev d) wsG ltac:(lia)) as L16p.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ah L, dl_Ah L + 2 * hsG); (dl_Ap L, dl_Ap L + (2 * wsG))] mb) as MUf.

  unhide4 SEP1 SEP4 SEPh SEPp.
  zstep. ck3. sl. zs. zs. zs.

  zstep. zstep. zstep. zstep. sl. zs. zstep. zs. zs. zstep. zstep. sl.
  zs. zstep. zstep. zstep. rewrite (sgtz_wsG wsG) by lia.
  rewrite (@bs_guardB wsG hsG lbG (ds_block_start d)) by lia. gF.
  zstep. sl. zstep. zs.

  zstep. zstep. sl. zs. zstep.
  pose proof (eq_refl (ins_clampG d wsG)) as ECL. unfold ins_clampG in ECL at 1.
  destruct (Z.ltb_spec (ds_strstart d - wsG) (ds_insert d)) as [CL|CL];
    [ zstep; brF; zstep; zstep; if_false; zs | zstep; brT ].
  all: rename ECL into EIC.
  all: rewrite EIC in GD.
  all: clear UH1 UH2 UH3 UH4.

  all: zstep; zstep; sl; ck3; zstep; zs; rewrite Wws; sl.
  all: zstep; zstep; sl; zs; rewrite Whs; zs; zstep; zstep.

  all: replace (Z.shiftl hsG 1) with (2 * hsG) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 1) with 2; lia).
  all: gF; zstep; zstep; zstep; gX; zstep; rewrite (land1_mod2 (dl_Ah L)) by (clear - GRw GRh GRl GRwa GRha GRla Rh; Z.div_mod_to_equations; lia); gF.
  all: zstep; zstep.

  all: replace (wz ((2 * hsG) + dl_Ah L + -2)) with (wz (dl_Ah L + 2 * (hsG - 1))) by (f_equal; lia).
  all: replace (wz ((2 * hsG) + dl_Ah L)) with (wz (dl_Ah L + 2 * hsG)) by (f_equal; lia).
  all: eapply evt_cut;
    [ eapply (fwA_shloop1 RT AF Σ L lo sp gp tp mb LAY BEL LOW LV LO SPH AMb (Z.to_nat (hsG - 1)) hsG (ds_head d));
      [lia| lia| exact MU| exact WM| exact Ghead| exact Whl| exact Whb| assumption] |].
  all: cbv beta; intros ms1 (w14 & w15 & m1 & -> & MUh & WMh & MU1 & WM1 & MI1 & HEAD1); unfold fwR, FW_SH1X.
  all: clear MU WM Ghead.
  all: unhide4 SEPh SEP2 SEP5 SEP7.
  all: lazymatch type of MUh with munch _ ?ma ?mc => transport_after_call_fast bosegs ma mc MUh WMh end.
  all: clear UH1 UH2 UH3 UH4.
  all: pose proof (av16_zlength (slide_hash_loop (Z.to_nat hsG) (ds_head d) hsG wsG) hsG ltac:(lia)) as L16h1.

  all: zstep; zstep; sl; zs; zstep; zstep.
  all: replace (Z.shiftl wsG 1) with (2 * wsG) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 1) with 2; lia).
  all: gF; zstep; zstep; zstep; gX; zstep; rewrite (land1_mod2 (dl_Ap L)) by (clear - GRw GRh GRl GRwa GRha GRla Rp; Z.div_mod_to_equations; lia); gF.
  all: zstep; zstep; zstep.
  all: replace (wz ((2 * wsG) + dl_Ap L + -2)) with (wz (dl_Ap L + 2 * (wsG - 1))) by (f_equal; lia).
  all: replace (wz ((2 * wsG) + dl_Ap L)) with (wz (dl_Ap L + 2 * wsG)) by (f_equal; lia).
  all: eapply evt_cut;
    [ eapply (fwA_shloop2 RT AF Σ L lo sp gp tp mb LAY BEL LOW LV LO SPH AMb (Z.to_nat (wsG - 1)) wsG (ds_prev d));
      [lia| lia| exact MU1| exact WM1| exact Gprev| exact Wpl| exact Wpb| exact MI1] |].
  all: cbv beta; intros ms2 (u14 & u15 & m2 & -> & MUp & WMp & MU2 & WM2 & MI2 & PREV2); unfold fwR, FW_SH2X.
  all: clear MUh WMh MU1 WM1 Gprev.
  all: unhide4 SEPp SEP3 SEP6 SEP7.
  all: lazymatch type of MUp with munch _ ?ma ?mc => transport_after_call_fast bosegs ma mc MUp WMp end.
  all: clear UH1 UH2 UH3 UH4.
  (* mmap-port 1.4 DEV (as        's ASan 1.4 edition): slide_hash now sets s->slid = 1 (       ..       ):
     ld a0,40(sp) (slot 40 = s + 5960); the shadow check of s + 5960 (srl, add, lb a2, bnez a2: not taken, the state
     chunk is live); li a1,1; sw a1,0(a0), a store into the D group's slid junk word (CB 4 h4). Then 1.3.1's
     continuation at        , which reloads a0 = wsG. *)
  all: clear MUp. all: unhide4 SEPh SEPp SEP4 SEP1. all: unfold fw_W in MU2.
  all: zstep. all: zstep. all: zstep. all: zstep.
  all: zstep. all: if_false.
  all: zstep.
  all: pose proof (av16_zlength (slide_hash_loop (Z.to_nat wsG) (ds_prev d) wsG wsG) wsG ltac:(lia)) as L16p2.
  all: zstep.
  all: clear UH1 UH2 UH3 UH4.

  all: zstep; zstep; zs; replace (wsG + more) with (more + wsG) by lia.
  all: apply evt_done; exn_14; split; [reflexivity|].
  all: split; [exact MU2|]; split; [exact WM2|]; split; [exact MI2|]; split; [exact STK|]; split; [| split; [exact FRL| split; [exact ZS| exact ZSH]]].

  all: tr_groupsBf MUf GEO SEPh SEPp SEP8 SEP9 SEP10 SEPsb SEPhb SEPpb; dsred_in GB; dsred_in GC; dsred_in Glt; dsred_in Gdt; dsred_in Gbt; dsred_in Gblc; dsred_in Gheap; dsred_in Gdep; dsred_in Gwin; dsred_in Gpend.
  all: rewrite (fw_slide_eqgG d wsG hsG more) by lia; unfold fw_slide4G.
  all: destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
       dsred_in l1; dsred_in l2; dsred_in l3; dsred_in l4; dsred_in l5; dsred_in l6; dsred_in l7; dsred_in l8; dsred_in l9; dsred_in l10; dsred_in l11; dsred_in l12; dsred_in l13;
       rewrite ?arr_len_blit in l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13.
  all: constructor;
    [ exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac]; try apply ms_machG
    | dsred; exact GB
    | dsred; exact GC
    | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
    | dsred; exact Glt | dsred; exact Gdt | dsred; exact Gbt | dsred; exact Gblc | dsred; exact Gheap | dsred; exact Gdep
    | unfold dwinGs; dsred; exact Gwin
    | unfold dprevGs, u16arr; dsred; exact PREV2
    | unfold dheadGs, u16arr; dsred; exact HEAD1
    | dsred; exact Gpend
    | constructor; dsred; rewrite ?slide_hash_loop_len, ?arr_len_blit; first [assumption| lia]
    | exact LAY0 | assumption| assumption].
Qed.
End SLD.
