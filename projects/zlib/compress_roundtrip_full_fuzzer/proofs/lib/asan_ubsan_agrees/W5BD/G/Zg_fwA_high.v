(* W5BD clone (                         ,                       ): W5BR/G/Zg_fwA_high.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fwA_high.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fwA_high.v from live:BOBB/Zg_fwA_high.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 4d2a6c6de02c5f9dca05ad0eb71c3f20 *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_fwA_high.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac join_x24 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 ?x8 (TNode TEmpty (Some _) TEmpty)) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bosegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac pg := match goal with |- ?g => idtac g end.

Ltac join_x8 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 (Some _) ?N24) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bosegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 (Some v) N24) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bosegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

Section HI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word).

Variables (v8 v16 v24 : word) (c72 : cell) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Hypothesis C72 : csize c72 = 8%nat.
Let S := dl_S L.

Let FRa := let s := dl_As L in
  [C8 v8; C8 v16; C8 v24; C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72].
Let FRb := let s := dl_As L in
  [C8 (wz (wsG - 262)); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz wsG);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG X.

Lemma H_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fwA_h0g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono bosegs m0 m ->
  mem_inv bosegs m -> stk bosegs m lo (sp + -288) -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -288) FRa -> rw_cells bosegs m (sp + -208) FRb ->
  rw_cells bosegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bosegs m S 14 ->
  (ds_window_size X <= ds_high_water X \/ ds_strstart X + ds_lookahead X + WIN_INIT <= ds_high_water X) ->
  evt bosegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (fill_window_high X) zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until zresv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH CASE. unfold FW_HIGH, fwR in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  unfold WIN_INIT, MAX_MATCH in CASE.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_D GD.

  zstep. zstep. zstep. zstep. sl. zstep. zstep. sl. zstep. zs. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    rewrite (P.Z_fw_model.fwh_none X) by lia.
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH); [exact MU| exact WM| exact MI| exact STK| exact ST0| exact FRa0| exact FRb0| exact ZS| exact ZSH].
  - destruct CASE as [CASE|CASE]; [exfalso; lia|].

    zstep. zstep. sl. zstep. zstep. zs. sl. zs. zstep.
    zstep. brT.
    zstep. zstep. brT.
    rewrite (P.Z_fw_model.fwh_c X) by (unfold WIN_INIT, MAX_MATCH; lia).
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH); [exact MU| exact WM| exact MI| exact STK| exact ST0| exact FRa0| exact FRb0| exact ZS| exact ZSH].
Qed.

Lemma fwA_hAg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -288) FRa -> rw_cells bosegs m (sp + -208) FRb ->
  ds_high_water X < ds_window_size X -> ds_high_water X < ds_strstart X + ds_lookahead X ->
  evt bosegs (eq (MS (mkR (wz FW_MSA_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_a X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + (ds_lookahead X + ds_strstart X))) (wz 0) (wz (P.Z_fw_model.fwh_init_a X)) (wz 0) x14 x15 x16 x17
                        x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
                        (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
                   F (wz e_asan_memset) fc None m (seg_rom bosegs)))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRa0 FRb0 C1 C2. unfold FW_HIGH, FW_MSA_RA, e_asan_memset, fwR, fwA_saved in *. unfold S, FRa, FRb in *.
  cbv zeta in FRa0, FRb0 |- *. cbn [app] in FRb0 |- *.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA. open_D GD.
  assert (IA : P.Z_fw_model.fwh_init_a X = (if ds_window_size X - (ds_lookahead X + ds_strstart X) <? 258 then ds_window_size X - (ds_lookahead X + ds_strstart X) else 258)).
  { unfold P.Z_fw_model.fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)).
    destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia. }
  zstep. zstep. zstep. zstep. sl. zstep. zstep. sl. zstep. zs. zs.
  zstep. brF.
  zstep. zstep. sl. zstep. zstep. zs. sl. zs. zstep.
  zstep. brF.

  zstep. zstep. sl. zstep. zs. zstep. gF. gF. gF.

  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_a X)) 0x89e04.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); lia.
    - zstep. apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); lia. }
  intros ms' ->.
  zstep. zstep. zstep.
  replace (wz (ds_lookahead X + ds_strstart X + dl_Aw L)) with (wz (dl_Aw L + (ds_lookahead X + ds_strstart X))) by (f_equal; lia).
  apply evt_done. reflexivity.
Qed.

Lemma fwA_hBg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -288) FRa -> rw_cells bosegs m (sp + -208) FRb ->
  ds_high_water X < ds_window_size X -> ds_strstart X + ds_lookahead X <= ds_high_water X -> ds_high_water X < ds_strstart X + ds_lookahead X + WIN_INIT ->
  evt bosegs (eq (MS (mkR (wz FW_MSB_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_b X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + ds_high_water X)) (wz 0) (wz (P.Z_fw_model.fwh_init_b X)) (wz 1) (wz 0) x15 x16 x17
                        x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
                        (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
                   F (wz e_asan_memset) fc None m (seg_rom bosegs)))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRa0 FRb0 C1 C2 C3. unfold FW_HIGH, FW_MSB_RA, e_asan_memset, fwR, fwA_saved in *. unfold S, FRa, FRb in *.
  cbv zeta in FRa0, FRb0 |- *. cbn [app] in FRb0 |- *.
  unfold WIN_INIT, MAX_MATCH in C3.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA. open_D GD.
  assert (IB : P.Z_fw_model.fwh_init_b X = (if ds_lookahead X + ds_strstart X + 258 - ds_high_water X <? ds_window_size X - ds_high_water X
                                          then ds_lookahead X + ds_strstart X + 258 - ds_high_water X else ds_window_size X - ds_high_water X)).
  { unfold P.Z_fw_model.fwh_init_b, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)).
    destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X));
    destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia. }
  zstep. zstep. zstep. zstep. sl. zstep. zstep. sl. zstep. zs. zs.
  zstep. brF.
  zstep. zstep. sl. zstep. zstep. zs. sl. zs. zstep.
  zstep. brT.
  zstep. zstep. brF.

  zstep. zstep. sl. zstep. zs. zstep. gF. zstep. zstep. zstep. gX.

  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_b X)) 0x89e68.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia.
    - zstep. apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia. }
  intros ms' ->.
  assert (RIB : 0 <= P.Z_fw_model.fwh_init_b X < (2 * wsG))
    by (rewrite IB; destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia).
  zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep.
  replace (wz (ds_high_water X + dl_Aw L)) with (wz (dl_Aw L + ds_high_water X)) by (f_equal; lia).
  replace (Z.b2z (ds_high_water X + dl_Aw L <? 1)) with 0 by (destruct (Z.ltb_spec (ds_high_water X + dl_Aw L) 1); [exfalso; lia| reflexivity]).
  apply evt_done. reflexivity.
Qed.

Local Ltac fw_move_groups MUf :=
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    try (match goal with H : dwinGs ?sg ma ?L ?s ?zG |- _ => apply (@dwinGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sw _ _ _ _ _ LAY) as Y; unfold apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart in Y; clear - GR Y; slia] end);
    try (match goal with H : dprevGs ?sg ma ?L ?s ?zG |- _ => apply (@dprevGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sp _ _ _ _ _ LAY) as Y; unfold apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart in Y; clear - GR Y; slia] end);
    try (match goal with H : dheadGs ?sg ma ?L ?s ?zG |- _ => apply (@dheadGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sh _ _ _ _ _ LAY) as Y; unfold apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart in Y; clear - GR Y; slia] end);
    try (match goal with H : dpendGs ?sg ma ?L ?s ?zG |- _ => apply (@dpendGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sb _ _ _ _ _ LAY) as Y; unfold apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart in Y; clear - GR Y; slia] end)
  end.

Lemma fwA_hA2g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv cv : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono bosegs m0 m ->
  mem_inv bosegs m -> stk bosegs m lo (sp + -288) -> DSTAGs haI bosegs m L X' wsG hsG lbG -> rw_cells bosegs m (sp + -288) FRa -> rw_cells bosegs m (sp + -208) FRb ->
  rw_cells bosegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bosegs m S 14 -> 0 <= hv -> 0 <= cv -> hv + cv < 2^63 ->
  evt bosegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (cv + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSA_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz hv) (wz cv) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz FW_MSA_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until cv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH R1 R2 R3. unfold FW_MSA_RA in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold S in ZS, ZSH. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DSTAGs ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. zstep. sl. zs. zstep.
  tr_groupsAGs MUf. fw_move_groups MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRa0| exact FRb0| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption].
Qed.

Lemma fwA_hB2g : forall (x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono bosegs m0 m ->
  mem_inv bosegs m -> stk bosegs m lo (sp + -288) -> DSTAGs haI bosegs m L X' wsG hsG lbG -> rw_cells bosegs m (sp + -288) FRa -> rw_cells bosegs m (sp + -208) FRb ->
  rw_cells bosegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bosegs m S 14 -> 0 <= hv -> 0 <= ds_high_water X' -> hv + ds_high_water X' < 2^63 ->
  evt bosegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (ds_high_water X' + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSB_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz hv) x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz FW_MSB_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72 GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until hv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH R1 R2 R3. unfold FW_MSB_RA in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold S in ZS, ZSH. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DSTAGs ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. sl. zs. zstep. zstep. zstep. if_true. zs. zstep.
  tr_groupsAGs MUf. fw_move_groups MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRa0| exact FRb0| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption].
Qed.
End HI.
