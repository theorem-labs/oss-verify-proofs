(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fwA_high.v md5                                  *)
(* w5a-carry (            ): A/Zg_fwA_high.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 0cd7c8d6ebd182219c825cf54e63c025 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Asan.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Ltac join_x8 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 (Some _) ?N24) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 (Some v) N24) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Section HI.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word).
Variables (j0 : list byte) (v8 v16 v24 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Let S := dl_S L.
Let FRM := (fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf wsG hsG X.

Lemma H_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fwA_h0g : forall (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono asegs m0 m ->
  mem_inv asegs m -> stk asegs m lo (sp + -320) -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320)
    FRM ->
  rw_cells asegs m S (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 ->
  (ds_window_size X <= ds_high_water X \/ ds_strstart X + ds_lookahead X + WIN_INIT <= ds_high_water X) ->
  evt asegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (fill_window_high X) zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_HIGH) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until zresv. intros AM MU WM MI STK ST FRL ZS ZSH CASE. unfold FW_HIGH, fwR, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  unfold WIN_INIT, MAX_MATCH in CASE.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_D GD.
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    rewrite (P.Z_fw_model.fwh_none X) by lia.
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 LO LOS SPH); [exact MU| exact WM| exact MI| exact STK| exact ST0| exact FRL| exact ZS| exact ZSH].
  - destruct CASE as [CASE|CASE]; [exfalso; lia|].
    zstep. zstep. zstep. if_false. zstep. zs. zstep. if_false. zstep. zs. zstep.
    zstep. brT.
    zstep. zstep. brT.
    rewrite (P.Z_fw_model.fwh_c X) by (unfold WIN_INIT, MAX_MATCH; lia).
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 LO LOS SPH); [exact MU| exact WM| exact MI| exact STK| exact ST0| exact FRL| exact ZS| exact ZSH].
Qed.

Lemma fwA_hAg : forall (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  ds_high_water X < ds_window_size X -> ds_high_water X < ds_strstart X + ds_lookahead X ->
  evt asegs (eq (MS (mkR (wz FW_MSA_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_a X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + (ds_lookahead X + ds_strstart X))) (wz 0) (wz (P.Z_fw_model.fwh_init_a X)) x13 x14 x15 x16 x17
                        (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
                        (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112)))
                   F (wz e_asan_memset) fc None m (seg_rom asegs)))
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_HIGH) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL C1 C2. unfold FW_HIGH, FW_MSA_RA, e_asan_memset, fwR, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA. open_D GD.
  assert (IA : P.Z_fw_model.fwh_init_a X = (if 258 <? ds_window_size X - (ds_lookahead X + ds_strstart X) then 258 else ds_window_size X - (ds_lookahead X + ds_strstart X))).
  { unfold P.Z_fw_model.fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity. }
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
  zstep. brF.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. if_false. zstep. zs. zstep.
  zstep. brF.
  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_a X)) 0x89cec.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia.
    - zstep. apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia. }
  intros ms' ->.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma fwA_hBg : forall (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  ds_high_water X < ds_window_size X -> ds_strstart X + ds_lookahead X <= ds_high_water X -> ds_high_water X < ds_strstart X + ds_lookahead X + WIN_INIT ->
  evt asegs (eq (MS (mkR (wz FW_MSB_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_b X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + ds_high_water X)) (wz 0) (wz (P.Z_fw_model.fwh_init_b X)) x13 x14 x15 x16 x17
                        (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
                        (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112)))
                   F (wz e_asan_memset) fc None m (seg_rom asegs)))
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_HIGH) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL C1 C2 C3. unfold FW_HIGH, FW_MSB_RA, e_asan_memset, fwR, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  unfold WIN_INIT, MAX_MATCH in C3.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA. open_D GD.
  assert (IB : P.Z_fw_model.fwh_init_b X = (if ds_window_size X - ds_high_water X <? ds_lookahead X + ds_strstart X + 258 - ds_high_water X
                                          then ds_window_size X - ds_high_water X else ds_lookahead X + ds_strstart X + 258 - ds_high_water X)).
  { unfold P.Z_fw_model.fwh_init_b, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity. }
  zstep. zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
  zstep. brF.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. if_false. zstep. zs. zstep.
  zstep. brT.
  zstep. zstep. brF.
  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_b X)) 0x89d38.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia.
    - zstep. apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia. }
  intros ms' ->.
  assert (RIB : 0 <= P.Z_fw_model.fwh_init_b X < (2 * wsG)) by (rewrite IB; destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_lookahead X + ds_strstart X + 258 - ds_high_water X)); lia).
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Local Ltac fw_move_groups MUf :=
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    try (match goal with H : dwinGs ?sg ma ?L ?s ?zG |- _ => apply (@dwinGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sw _ _ _ _ _ LAY) as Y; unfold
             apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart in Y; clear - GR Y;
             slia] end);
    try (match goal with H : dprevGs ?sg ma ?L ?s ?zG |- _ => apply (@dprevGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sp _ _ _ _ _ LAY) as Y; unfold
             apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart in Y; clear - GR Y;
             slia] end);
    try (match goal with H : dheadGs ?sg ma ?L ?s ?zG |- _ => apply (@dheadGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sh _ _ _ _ _ LAY) as Y; unfold
             apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart in Y; clear - GR Y;
             slia] end);
    try (match goal with H : dpendGs ?sg ma ?L ?s ?zG |- _ => apply (@dpendGs_munch sg ma mb L s zG W) in H;
           [| exact MUf | cbn [disjoint_from]; let Y := fresh "SEPq" in pose proof (lag_sb _ _ _ _ _ LAY) as Y; unfold
             apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart in Y; clear - GR Y;
             slia] end)
  end.

Lemma fwA_hA2g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv cv : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono asegs m0 m ->
  mem_inv asegs m -> stk asegs m lo (sp + -320) -> DSTAGs haG asegs m L X' wsG hsG lbG -> rw_cells asegs m (sp + -320)
    FRM ->
  rw_cells asegs m S (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 -> 0 <= hv -> 0 <= cv -> hv
    + cv < 2^63 ->
  evt asegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (cv + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSA_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz hv) (wz cv) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 x30 x31)
        F (wz FW_MSA_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until cv. intros AM MU WM MI STK ST FRL ZS ZSH R1 R2 R3. unfold FW_MSA_RA, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in
    ZS.
  open_DSTAGs ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. zstep. zstep. if_false. zs. zstep.
  tr_groupsAGs MUf. fw_move_groups MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRL| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption].
Qed.

Lemma fwA_hB2g : forall (x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 x30 x31 : word) F (fc : fcsr0) (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv : Z),
  (forall m', munch (fw_W L wsG hsG lbG lo sp) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') -> munch (fw_W L wsG hsG lbG lo sp) m0 m -> wmono asegs m0 m ->
  mem_inv asegs m -> stk asegs m lo (sp + -320) -> DSTAGs haG asegs m L X' wsG hsG lbG -> rw_cells asegs m (sp + -320)
    FRM ->
  rw_cells asegs m S (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh asegs m S 14 -> 0 <= hv -> 0 <=
    ds_high_water X' -> hv + ds_high_water X' < 2^63 ->
  evt asegs (finpost L wsG hsG lbG X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (ds_high_water X' + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSB_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz hv) x9 x10 x11 x12 x13 x14 x15 x16 x17
             (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 x30 x31)
        F (wz FW_MSB_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV FW GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until hv. intros AM MU WM MI STK ST FRL ZS ZSH R1 R2 R3. unfold FW_MSB_RA, fwA_slots, fwA_saved in *. unfold S, FRM in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in
    ZS.
  open_DSTAGs ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_true. zs. zstep.
  tr_groupsAGs MUf. fw_move_groups MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRL| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption].
Qed.
End HI.
