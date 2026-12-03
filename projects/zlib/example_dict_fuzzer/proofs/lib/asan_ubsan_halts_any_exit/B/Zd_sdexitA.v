(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_fw_model Zp_slow_model Zp_slow_kit Zgp_fw_model Zgp_fw_insert Zd_sdloop Zd_sdexit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit Zp_bkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZGp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_defl_iface Zp_fwA_defs Zp_fwA_w0 Zp_fwA_sloop Zp_fwA_tail Zd_sdloopA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_dkit.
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac pick_inside :=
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

Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.

Definition ZSDA_EXIT : Z := 0x87388.
Definition ZSDA_EPI : Z := 0x86cc8.

Section EX.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (me : mem).
Hypothesis LO : lo + 512 <= sp + -288.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo (sp + -288).
Hypothesis SLO : dl_S L + 112 <= lo.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (sd_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.

Lemma K_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof. apply LV. do 4 right. left. reflexivity. Qed.

Definition sdA_saved : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition sdA_slots (wni wai : word) : list cell :=
  [C8 wni; C8 (wz (Z.shiftr (dl_S L) 3 + SHB)); C8 wai; C8 (wz (Z.shiftr (dl_S L + 8) 3 + SHB)); C8 (wz (dl_S L + 8));
   C8 (wz (dl_As L + 152)); C8 (wz (Z.shiftr (dl_As L + 48) 3 + SHB)); C8 (wz 1); C8 (wz (dl_As L + 48));
   C8 (wz (Z.shiftr (dl_As L + 5932) 3)); C8 (wz (dl_As L + 5932))].

Definition sdA_frameX (j0 : list byte) (wni wai : word) (j1 : list byte) : list cell :=
  CB 32 j0 :: sdA_slots wni wai ++ CB 64 j1 :: sdA_saved.

Definition sdA_zs (wn wa : word) (q1 q2 q3 : list byte) (c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15 : word) : list cell :=
  [C8 wn; C4 wa; CB 4 q1; C8 c3; C8 c4; C4 c5; CB 4 q2; C8 c7; C8 c8; C8 c9; C8 c10; C8 c11; C8 c12; C4 c13; CB 4 q3; C8 c14; C8 c15].

Definition sdxA_post (m : mem) (T : deflate_state) (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte)
    (q1 q2 q3 : list byte) (c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15 : word) (wni wai : word) : machine_state -> Prop :=
  fun ms' => exists m',
    ret_st ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms'
    /\ munch [(dl_S L, dl_S L + 12); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m m'
    /\ wmono bsegs m m' /\ munch (sd_W L lo sp) me m' /\ wmono bsegs me m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo sp
    /\ rw_cells bsegs m' (dl_As L) (dsA_cells L (P.Zd_sdexit.sd_finX T) hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells bsegs m' (dl_As L + 5881) (dsD_cells L (P.Zd_sdexit.sd_finX T) hD0 hD1 hD2 hD3 hD4)
    /\ rw_cells bsegs m' (dl_S L) (sdA_zs wni wai q1 q2 q3 c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15).

Lemma sdA_exit : forall (T : deflate_state) (m : mem) (y5 y6 y7 y8 y9 y11 y12 y13 y14 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y31 wni wai wni0 wai0 : word)
    (F : bvmap 5 word) (fc : bv 32) (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 q1 q2 q3 j0 j1 : list byte) (c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15 : word),
  fw_wf (dl_ws L) (dl_hs L) T ->
  munch (sd_W L lo sp) me m -> wmono bsegs me m -> mem_inv bsegs m ->
  stk bsegs m lo (sp + -288) ->
  rw_cells bsegs m (sp + -288) (sdA_frameX j0 wni wai j1) ->
  zsh bsegs m (dl_S L) 14 ->
  rw_cells bsegs m (dl_As L) (dsA_cells L T hA1 hA2 hA3 hA4 hA5) ->
  rw_cells bsegs m (dl_As L + 5881) (dsD_cells L T hD0 hD1 hD2 hD3 hD4) ->
  rw_cells bsegs m (dl_S L) (sdA_zs wni0 wai0 q1 q2 q3 c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15) ->
  le4 wai = le4 (zx32 wai) ->
  evt bsegs (sdxA_post m T hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 q1 q2 q3 c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15 wni wai)
    (MS (mkR (wz (dl_As L)) (wz (sp + -288)) gp tp y5 y6 y7 y8 y9 (wz (dl_S L)) y11 y12 y13 y14 (wz (ds_lookahead T)) y16 y17
             (wz (dl_As L + 172)) y19 y20 y21 (wz SHB) y23 y24 y25 y26 y27 y28 y29 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) y31)
        F (wz ZSDA_EXIT) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV AM SLO LOW.
  intros T m y5 y6 y7 y8 y9 y11 y12 y13 y14 y16 y17 y19 y20 y21 y23 y24 y25 y26 y27 y28 y29 y31 wni wai wni0 wai0 F fc
    hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 q1 q2 q3 j0 j1 c3 c4 c5 c7 c8 c9 c10 c11 c12 c13 c14 c15 FW MU WM MI STK FR ZSH GA GD ZS WAI.
  unfold ZSDA_EXIT.
  pose proof (munch_refl [(dl_S L, dl_S L + 12); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m) as MU0.
  pose proof (wmono_refl bsegs m) as WM0.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof K_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  unfold dsA_cells in GA. unfold dsD_cells in GD. unfold sdA_frameX, sdA_slots, sdA_saved in FR. cbn [app] in FR. unfold sdA_zs in ZS.
  unfold sd_W in MU, AM.
  pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zs _ _ LAY) as QZs. pose proof (la_zS _ _ LAY) as QZS.
  unfold apart in QSs. unfold sh_apart in QZs, QZS.
  assert (QZs' : dl_As L + 5968 <= Z.shiftr (dl_S L) 3 + SHB \/ Z.shiftr (dl_S L) 3 + SHB + 14 <= dl_As L)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold shad in QZs; exact QZs).
  assert (QZS' : dl_S L + 112 <= Z.shiftr (dl_S L) 3 + SHB \/ Z.shiftr (dl_S L) 3 + SHB + 14 <= dl_S L)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold shad in QZS; exact QZS).

  zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zs.
  zstep. zstep. zstep. zstep. if_false. zs.
  zstep. zstep. if_false. zs.
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zs.
  zstep. zstep. zstep. zstep. if_false. zs.
  zstep. zstep. zstep. zstep. zstep. if_false. zs.
  zstep. zstep. if_false. zstep. zs.
  zstep. zstep. zstep. if_false. zstep. zs.
  zstep. zstep. if_false. zstep. zs. zstep.
  zstep. do 13 zstep.
  release_frame FR STK sp.
  zstep.
  replace (wz (sp + -288 + 288)) with (wz sp) by (f_equal; lia).
  name_mem m1.
  zstep. apply evt_done.
  rewrite ?bv_swrap32_id in GA by lia.
  replace (Z.land (ds_strstart T + ds_lookahead T) 4294967295) with (ds_strstart T + ds_lookahead T) in GA
    by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  unfold sdxA_post. exists m1.
  split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [exact STK|].
  split; [unfold dsA_cells, P.Zd_sdexit.sd_finX; dsred; close_cells GA|].
  split; [unfold dsD_cells, P.Zd_sdexit.sd_finX; dsred; close_cells GD|].
  close_cells ZS.
  all: unfold sdA_zs; cbn; repeat split; first [reflexivity | lia].
Qed.
End EX.
