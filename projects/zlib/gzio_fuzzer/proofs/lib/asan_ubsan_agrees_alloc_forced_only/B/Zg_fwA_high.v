(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 231 of its 266 lines of code are new or changed and 412 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fwA_high.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit Z_fwA_w0 Z_fwA_high.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac pg := match goal with |- ?g => idtac g end.

Ltac join_x8 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 (Some _) ?N24) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 (Some v) N24) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

Section HI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word).

Variables (v8 v16 v24 : word) (c72 : cell) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Hypothesis C72 : csize c72 = 8%nat.
Let S := dl_S L.

Let FRa := let s := dl_As L in
  [C8 v8; C8 v16; C8 v24; C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72].
Let FRb := let s := dl_As L in
  [C8 (wz 32506); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz 32768);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf 32768 32768 X.

Lemma H_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fwA_h0g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (fw_W L lo sp) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') -> munch (fw_W L lo sp) m0 m -> wmono bsegs m0 m ->
  mem_inv bsegs m -> stk bsegs m lo (sp + -288) -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  rw_cells bsegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 ->
  (ds_window_size X <= ds_high_water X \/ ds_strstart X + ds_lookahead X + WIN_INIT <= ds_high_water X) ->
  evt bsegs (finpost L X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (fill_window_high X) zp1 zp2 zp3 zresv)
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until zresv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH CASE. unfold FW_HIGH, fwR in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  unfold WIN_INIT, MAX_MATCH in CASE.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *.
  pose proof ST as ST0. open_DST ST. open_A GA. open_D GD.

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

Lemma fwA_hAg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  ds_high_water X < ds_window_size X -> ds_high_water X < ds_strstart X + ds_lookahead X ->
  evt bsegs (eq (MS (mkR (wz FW_MSA_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_a X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + (ds_lookahead X + ds_strstart X))) (wz 0) (wz (P.Z_fw_model.fwh_init_a X)) (wz 0) x14 x15 x16 x17
                        x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
                        (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
                   F (wz e_asan_memset) fc None m (seg_rom bsegs)))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until m. intros HA ST FRa0 FRb0 C1 C2. unfold FW_HIGH, FW_MSA_RA, e_asan_memset, fwR, fwA_saved in *. unfold S, FRa, FRb in *.
  cbv zeta in FRa0, FRb0 |- *. cbn [app] in FRb0 |- *.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA. open_D GD.
  assert (IA : P.Z_fw_model.fwh_init_a X = (if ds_window_size X - (ds_lookahead X + ds_strstart X) <? 258 then ds_window_size X - (ds_lookahead X + ds_strstart X) else 258)).
  { unfold P.Z_fw_model.fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta. rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)).
    destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); destruct (Z.ltb_spec 258 (ds_window_size X - (ds_lookahead X + ds_strstart X))); lia. }
  zstep. zstep. zstep. zstep. sl. zstep. zstep. sl. zstep. zs. zs.
  zstep. brF.
  zstep. zstep. sl. zstep. zstep. zs. sl. zs. zstep.
  zstep. brF.

  zstep. zstep. sl. zstep. zs. zstep. gF. gF. gF.

  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_a X)) 0x9d250.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); lia.
    - zstep. apply evt_done. rewrite IA. repeat f_equal. destruct (Z.ltb_spec (ds_window_size X - (ds_lookahead X + ds_strstart X)) 258); lia. }
  intros ms' ->.
  zstep. zstep. zstep.
  replace (wz (ds_lookahead X + ds_strstart X + dl_Aw L)) with (wz (dl_Aw L + (ds_lookahead X + ds_strstart X))) by (f_equal; lia).
  apply evt_done. reflexivity.
Qed.

Lemma fwA_hBg : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  ds_high_water X < ds_window_size X -> ds_strstart X + ds_lookahead X <= ds_high_water X -> ds_high_water X < ds_strstart X + ds_lookahead X + WIN_INIT ->
  evt bsegs (eq (MS (mkR (wz FW_MSB_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz (P.Z_fw_model.fwh_init_b X)) (wz (ds_lookahead X + ds_strstart X))
                        (wz (dl_Aw L + ds_high_water X)) (wz 0) (wz (P.Z_fw_model.fwh_init_b X)) (wz 1) (wz 0) x15 x16 x17
                        x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
                        (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
                   F (wz e_asan_memset) fc None m (seg_rom bsegs)))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_HIGH) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until m. intros HA ST FRa0 FRb0 C1 C2 C3. unfold FW_HIGH, FW_MSB_RA, e_asan_memset, fwR, fwA_saved in *. unfold S, FRa, FRb in *.
  cbv zeta in FRa0, FRb0 |- *. cbn [app] in FRb0 |- *.
  unfold WIN_INIT, MAX_MATCH in C3.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA. open_D GD.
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

  zstep. zstep. zstep. join_x8 (wz (P.Z_fw_model.fwh_init_b X)) 0x9d2b4.
  { if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    - apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia.
    - zstep. apply evt_done. rewrite IB. repeat f_equal.
      destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia. }
  intros ms' ->.
  assert (RIB : 0 <= P.Z_fw_model.fwh_init_b X < 65536)
    by (rewrite IB; destruct (Z.ltb_spec (ds_lookahead X + ds_strstart X + 258 - ds_high_water X) (ds_window_size X - ds_high_water X)); lia).
  zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep.
  replace (wz (ds_high_water X + dl_Aw L)) with (wz (dl_Aw L + ds_high_water X)) by (f_equal; lia).
  replace (Z.b2z (ds_high_water X + dl_Aw L <? 1)) with 0 by (destruct (Z.ltb_spec (ds_high_water X + dl_Aw L) 1); [exfalso; lia| reflexivity]).
  apply evt_done. reflexivity.
Qed.

Lemma fwA_hA2g : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv cv : Z),
  (forall m', munch (fw_W L lo sp) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') -> munch (fw_W L lo sp) m0 m -> wmono bsegs m0 m ->
  mem_inv bsegs m -> stk bsegs m lo (sp + -288) -> DST haI bsegs m L X' -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  rw_cells bsegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 -> 0 <= hv -> 0 <= cv -> hv + cv < 2^63 ->
  evt bsegs (finpost L X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (cv + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSA_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz hv) (wz cv) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz FW_MSA_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until cv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH R1 R2 R3. unfold FW_MSA_RA in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold S in ZS, ZSH. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. zstep. sl. zs. zstep.
  tr_groupsA MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRa0| exact FRb0| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0].
Qed.

Lemma fwA_hB2g : forall (x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m0 m : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (X' : deflate_state) (hv : Z),
  (forall m', munch (fw_W L lo sp) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') -> munch (fw_W L lo sp) m0 m -> wmono bsegs m0 m ->
  mem_inv bsegs m -> stk bsegs m lo (sp + -288) -> DST haI bsegs m L X' -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  rw_cells bsegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 -> 0 <= hv -> 0 <= ds_high_water X' -> hv + ds_high_water X' < 2^63 ->
  evt bsegs (finpost L X lo sp gp tp s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 F fc m0 (set_high_water X' (ds_high_water X' + hv)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz FW_MSB_RA) (wz (sp + -288)) gp tp x5 x6 x7 (wz hv) x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (dl_As L + 5952)) x20 x21 x22 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB))
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz FW_MSB_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV FW C72.
  intros until hv. intros AM MU WM MI STK ST FRa0 FRb0 ZS ZSH R1 R2 R3. unfold FW_MSB_RA in *.
  pose proof FRa0 as FRa1. pose proof FRb0 as FRb1. unfold FRa, FRb, fwA_saved in FRa1, FRb1. cbv zeta in FRa1, FRb1. cbn [app] in FRb1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold fw_W in AM, MU |- *. unfold S in ZS, ZSH. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  zstep. sl. zs. zstep. zstep. zstep. if_true. zs. zstep.
  tr_groupsA MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (fwA_epi L X lo sp gp tp v8 v16 v24 c72 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 C72 LO LOS SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 mm zp1 zp2 zp3 zresv);
    [exact MU| exact WM| assumption| assumption| | exact FRa0| exact FRb0| exact ZS| exact ZSH] end.
  constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
             | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0].
Qed.
End HI.
