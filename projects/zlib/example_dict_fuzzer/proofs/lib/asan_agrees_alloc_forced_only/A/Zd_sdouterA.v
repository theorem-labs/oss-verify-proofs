(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_fw_model Zp_slow_model Zp_slow_kit Zgp_fw_model Zgp_fw_insert Zd_sdkit Zd_sdfill Zd_sdloop Zd_sdexit Zd_sdmodel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe LmatchModel RefDeflSafeI5 ZSetDictFrameD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_defl_iface Zp_fwA_defs Zp_fwA_w0 Zp_fwA_sloop Zp_fwA_tail Zd_sdloopA Zd_sdexitA Zd_sdfillA.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Lemma le4_zx32 : forall w : word, le4 w = le4 (zx32 w).
Proof.
  intros w. unfold zx32. apply le4_wz_mod. change (2 ^ 32) with 4294967296. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Definition ZSDA_AFILL2 : Z := 0x86eec.
Definition ZSDA_AFILL1 : Z := 0x86c90.

Section OUT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (me : mem).
Variables (DD : Z) (wni wai : word).
Hypothesis LO : lo + 512 <= sp + -304.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo (sp + -304).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (sd_W L lo sp) me m' -> wmono asegs me m' -> ART RT Σ m'.
Hypothesis WAI : le4 wai = le4 (zx32 wai).

Lemma O_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof. apply LV. do 4 right. left. reflexivity. Qed.

Notation L' := (dl_iop L DD lo).

Definition sdA_frameB (j0 : list byte) (w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 : word) : list cell :=
  [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40] ++ sdA_slots L wni wai
  ++ [C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160; C8 w168; C8 w176; C8 (wz (dl_As L + 180)); C8 (wz (dl_S L))]
  ++ sdA_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

Definition sdA_frame1 (j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 : list byte) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; C8 wni; C8 (wz (Z.shiftr (dl_S L) 3 + SHB)); C8 wai;
   C8 (wz (Z.shiftr (dl_S L + 8) 3 + SHB)); C8 (wz (dl_S L + 8));
   CB 8 j88; CB 8 j96; CB 8 j104; CB 8 j112; CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160;
   CB 8 j168; CB 8 j176; CB 8 j184; C8 (wz (dl_S L))]
  ++ sdA_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

Definition sd_zsXA (c : cstrm) (p1 p2 p3 : list byte) (resv : word) : list cell :=
  C8 wni :: C4 wai :: CB 4 p1 :: C8 (wz (cs_total_in c)) :: C8 (wz (lo + Z.of_nat (length (cs_out_rev c))))
  :: C4 (wz (cs_avail_out c)) :: CB 4 p2 :: C8 (wz (cs_total_out c)) :: zs_priv_cells haI L (cs_msg c) (cs_data_type c) (cs_adler c) p3 resv.

Definition sdA_body_post (T : deflate_state) : machine_state -> Prop :=
  fun ms' => exists m',
    ret_st ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms'
    /\ munch (sd_W L lo sp) me m' /\ wmono asegs me m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
    /\ DST haI asegs m' L (P.Zd_sdfill.sd_finP T)
    /\ fw_wf (dl_ws L) (dl_hs L) T
    /\ (exists p1 p2 p3 resv, rw_cells asegs m' (dl_S L) (sd_zsXA (ds_strm T) p1 p2 p3 resv)).

Lemma sdA_finish : forall (T : deflate_state) (m : mem) (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 : word)
    (F : bvmap 5 word) (fc : bv 32) (j0 j1 p1 p2 p3 : list byte) (resv : word),
  fw_wf (dl_ws L) (dl_hs L) T ->
  munch (sd_W L lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  stk asegs m lo (sp + -304) ->
  rw_cells asegs m (sp + -304) (sdA_frameX L ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 wni wai j1) ->
  zsh asegs m (dl_S L) 14 ->
  DST haI asegs m L T ->
  rw_cells asegs m (dl_S L) (zs_call_cells haI L' (ds_strm T) p1 p2 p3 resv) ->
  evt asegs (sdA_body_post T)
    (MS (mkR y1 (wz (sp + -304)) gp tp y5 y6 y7 (wz SHB) (wz (dl_As L)) (wz (dl_S L)) y11 (wz (ds_lookahead T)) y13 y14 y15 y16 y17 y18
             y19 y20 y21 y22 y23 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) y25 y26 y27 y28 y29 y30 y31)
        F (wz ZSDA_EXIT) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM WAI.
  intros T m y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 F fc j0 j1 p1 p2 p3 resv
    FW MU WM MI STK FR ZSH ST ZS.
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof ST as ST'. open_DST ST'.
  destruct GA as (hA1 & hA2 & hA3 & hA4 & hA5 & GA). destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD).
  unfold zs_call_cells, zs_priv_cells, dl_iop in ZS. cbn [dl_S dl_As dl_NI dl_NO app] in ZS.
  eapply evt_mono.
  - eapply (sdA_exit RT AF Σ L lo sp ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LO LOS SPH LAY BEL ltac:(lia) LOW LV AM
              T m y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y25 y26 y27 y28 y29 y30 y31 wni wai);
      [exact FW| exact MU| exact WM| exact MI| exact STK| exact FR| exact ZSH| exact GA| exact GD| exact ZS| exact WAI].
  - cbv beta. intros ms' (m' & RS & MUx & WMx & MU' & WM' & MI' & STK' & GA' & GD' & ZS').
    tr_groupsA MUx.
    unfold sdA_body_post. exists m'.
    split; [exact RS|]. split; [exact MU'|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact STK'|].
    split.
    + change (P.Zd_sdexit.sd_finX T) with (P.Zd_sdfill.sd_finP T) in GA', GD'.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD'
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
                   | close_lens LENS| exact LAY0].
    + split; [exact FW|].
      do 4 eexists. unfold sd_zsXA, zs_priv_cells. exact ZS'.
Qed.

Lemma frameB_X : forall m (j0 : list byte) (w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 : word),
  rw_cells asegs m (sp + -304) (sdA_frameB j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176) ->
  rw_cells asegs m (sp + -304) (sdA_frameX L ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     (cells_bytes [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40]) wni wai
     (cells_bytes [C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160; C8 w168; C8 w176; C8 (wz (dl_As L + 180))])).
Proof.
  intros m j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 H. unfold sdA_frameB in H.
  apply (rw_cells_merge asegs m (sp + -304) [] [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40]) in H. cbn [app] in H.
  change (rw_cells asegs m (sp + -304)
    ((CB (cells_size [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40]) (cells_bytes [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40])
       :: sdA_slots L wni wai)
     ++ [C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160; C8 w168; C8 w176; C8 (wz (dl_As L + 180))]
     ++ (C8 (wz (dl_S L)) :: sdA_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))) in H.
  apply rw_cells_merge in H. unfold sdA_frameX. exact H.
Qed.

Lemma sdA_after2 : forall (X3 : deflate_state) (m : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x25 x27 y28 y29 y30 y31 : word)
    (j0 : list byte) (w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 : word) (F : bvmap 5 word) (fc : bv 32),
  fw_wf (dl_ws L) (dl_hs L) X3 -> ds_lookahead X3 = 2 ->
  munch (sd_W L lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  stk asegs m lo (sp + -304) ->
  rw_cells asegs m (sp + -304) (sdA_frameB j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176) ->
  zsh asegs m (dl_S L) 14 ->
  DREP haI asegs m L' X3 ->
  evt asegs (sdA_body_post X3)
    (MS (mkR y1 (wz (sp + -304)) gp tp y5 y6 y7 (wz SHB) (wz (dl_As L)) y10 y11 y12 y13 y14 y15 y16 y17 x18
             x19 x20 x21 x22 x23 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x25 (wz 2) x27 y28 y29 y30 y31)
        F (wz ZSDA_AFILL2) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM WAI.
  intros X3 m y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x25 x27 y28 y29 y30 y31
    j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 F fc FW3 ELK3 MU WM MI STK FR ZSH DR.
  unfold ZSDA_AFILL2.
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof O_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -304)) = sp + -304) by (apply unsigned_lit; lia).
  destruct DR as [ZS ST]. apply DST_iop_backA in ST.
  pose proof ST as ST'. open_DST ST'. open_A GA.
  pose proof FW3 as FW0. destruct FW0 as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  pose proof (frameB_X m j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 FR) as FRX.
  unfold sdA_frameB, sdA_slots, sdA_saved in FR. cbn [app] in FR.
  zstep. zstep. if_false.
  zstep. zs. zstep.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep.
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS FR.
  destruct ZS as (p1 & p2 & p3 & resv & ZS).
  eapply sdA_finish; [exact FW3| exact MU| exact WM| exact MI| exact STK| exact FRX| exact ZSH| exact ST| exact ZS].
Qed.

Definition sdaR1 (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 : word) : bvmap 5 word :=
  mkR y1 (wz (sp + -304)) gp tp y5 y6 y7 (wz SHB) (wz (dl_As L)) y10 y11 y12 y13 y14 y15 y16 y17
      (wz (dl_As L + 180)) y19 y20 y21 y22 (wz (dl_As L + 5932)) y24 (wz (dl_As L + 48)) (wz 1)
      (wz (Z.shiftr (dl_As L + 48) 3 + SHB)) y28 y29 y30 y31.

Lemma frame1s_X : forall m j0 j8 j16 j24 j32 j40 j120 j128 j136 j144 j152 j160 j168 j176,
  rw_cells asegs m (sp + -304) ([CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40] ++ sdA_slots L wni wai
    ++ [CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; C8 (wz (dl_As L + 180)); C8 (wz (dl_S L))]
    ++ sdA_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  rw_cells asegs m (sp + -304) (sdA_frameX L ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     (cells_bytes [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40]) wni wai
     (cells_bytes [CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; C8 (wz (dl_As L + 180))])).
Proof.
  intros m j0 j8 j16 j24 j32 j40 j120 j128 j136 j144 j152 j160 j168 j176 H.
  apply (rw_cells_merge asegs m (sp + -304) [] [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40]) in H. cbn [app] in H.
  change (rw_cells asegs m (sp + -304)
    ((CB (cells_size [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40]) (cells_bytes [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40])
       :: sdA_slots L wni wai)
     ++ [CB 8 j120; CB 8 j128; CB 8 j136; CB 8 j144; CB 8 j152; CB 8 j160; CB 8 j168; CB 8 j176; C8 (wz (dl_As L + 180))]
     ++ (C8 (wz (dl_S L)) :: sdA_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))) in H.
  apply rw_cells_merge in H. unfold sdA_frameX. exact H.
Qed.

Lemma sdA_after1_lo : forall (X1 : deflate_state) (m : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 : word)
    (F : bvmap 5 word) (fc : bv 32) (j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 : list byte),
  fw_wf (dl_ws L) (dl_hs L) X1 -> ds_lookahead X1 < 3 ->
  munch (sd_W L lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  stk asegs m lo (sp + -304) ->
  rw_cells asegs m (sp + -304) (sdA_frame1 j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184) ->
  zsh asegs m (dl_S L) 14 ->
  DREP haI asegs m L' X1 ->
  evt asegs (sdA_body_post X1)
    (MS (sdaR1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31) F (wz ZSDA_AFILL1) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM WAI.
  intros X1 m y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 F fc
    j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 FW1 ELK1 MU WM MI STK FR ZSH DR.
  unfold ZSDA_AFILL1, sdaR1.
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof O_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -304)) = sp + -304) by (apply unsigned_lit; lia).
  destruct DR as [ZS ST]. apply DST_iop_backA in ST.
  pose proof ST as ST'. open_DST ST'. open_A GA.
  pose proof FW1 as FW0. destruct FW0 as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  unfold sdA_frame1, sdA_saved in FR. cbn [app] in FR.
  unfold sd_W in MU, AM.
  zstep. zstep. zstep. zstep. if_false.
  pose proof (munch_refl [(sp + -304, sp)] m) as MUf.
  destruct ZS as (p1 & p2 & p3 & resv & ZS). change (dl_S L') with (dl_S L) in ZS.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app] in ZS.
  zs. zs. zs. zs. zs.
  zs.
  zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  zstep.
  name_mem m1.
  tr_groupsA MUf.
  assert (ST1 : DST haI asegs m1 L X1)
    by (constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt
                     | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0]).
  pose proof (frame1s_X m1 j0 j8 j16 j24 j32 j40 j120 j128 j136 j144 j152 j160 j168 j176 FR) as FRX.
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend FR.
  fold (sd_W L lo sp) in MU, AM.
  eapply sdA_finish; [exact FW1| exact MU| exact WM| assumption| exact STK| exact FRX| exact ZSH| exact ST1| exact ZS].
Qed.

Definition sdA_call2_post (F : bvmap 5 word) (fc : bv 32) (X2 : deflate_state) : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                    (j0 : list byte) (w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176 : word),
    ms' = MS (mkR (wz ZSDA_AFILL2) (wz (sp + -304)) gp tp y5 y6 y7 (wz SHB) (wz (dl_As L)) (wz (dl_As L)) y11 y12 y13 y14 y15 y16 y17
                  (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 88) 3 + SHB))
                  (wz (dl_As L + 172)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 120) 3 + SHB)) (wz (Z.shiftr (dl_As L + 180) 3 + SHB))
                  (wz (Z.shiftr (dl_As L + 112) 3 + SHB)) (wz 2) (wz (Z.shiftr (dl_As L + 140) 3 + SHB)) y28 y29 y30 y31)
             F (wz ZA_FILL_WINDOW) fc None m' (seg_rom asegs)
    /\ munch (sd_W L lo sp) me m' /\ wmono asegs me m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -304)
    /\ rw_cells asegs m' (sp + -304) (sdA_frameB j0 w8 w16 w24 w32 w40 w120 w128 w136 w144 w152 w160 w168 w176)
    /\ zsh asegs m' (dl_S L) 14
    /\ DREP haI asegs m' L' X2.

Lemma sdA_after1_hi : forall (X1 : deflate_state) (m : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 : word)
    (F : bvmap 5 word) (fc : bv 32) (j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 : list byte),
  fw_wf (dl_ws L) (dl_hs L) X1 -> 3 <= ds_lookahead X1 < 256 -> 0 <= ds_ins_h X1 < 65536 ->
  munch (sd_W L lo sp) me m -> wmono asegs me m -> mem_inv asegs m ->
  stk asegs m lo (sp + -304) ->
  rw_cells asegs m (sp + -304) (sdA_frame1 j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184) ->
  zsh asegs m (dl_S L) 14 ->
  DREP haI asegs m L' X1 ->
  evt asegs (sdA_call2_post F fc (sd_trip X1))
    (MS (sdaR1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31) F (wz ZSDA_AFILL1) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM WAI.
  intros X1 m y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y28 y29 y30 y31 F fc
    j0 j8 j16 j24 j32 j40 j88 j96 j104 j112 j120 j128 j136 j144 j152 j160 j168 j176 j184 FW1 ELK1 IH1 MU WM MI STK FR ZSH DR.
  unfold ZSDA_AFILL1, sdaR1.
  pose proof BEL as BEL'. below_openA BEL'.
  assert (BEL2 : dlay_below L lo sp)
    by (unfold dlay_below in BEL |- *; destruct BEL as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8); repeat split; lia).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof O_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -304)) = sp + -304) by (apply unsigned_lit; lia).
  destruct DR as [ZS ST]. apply DST_iop_backA in ST.
  pose proof ST as ST'. open_DST ST'. open_A GA. open_win Gwin. open_u16 Gprev. open_u16 Ghead.
  pose proof FW1 as FW0. destruct FW0 as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  pose proof (P.Zd_sdmodel.sd_trip_run X1 ltac:(lia)) as ETR.
  destruct ZS as (p1 & p2 & p3 & resv & ZS). change (dl_S L') with (dl_S L) in ZS.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app] in ZS.
  unfold sdA_frame1, sdA_saved in FR. cbn [app] in FR.
  pose proof (munch_refl [(sp + -304, sp)] m) as MUf.
  unfold sd_W in MU, AM.

  zstep. zstep. zstep. zstep. if_false.
  zs. zs. zs. zs. zs.
  zs.
  zstep. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  do 48 zs.
  zs. zstep. if_false.
  zs. zs. zs. zstep. if_false.
  zs. zs. zstep. if_false.
  zs. zs. zs. zs. zs. zstep. if_false.
  zs. zstep. if_false.
  zs. zstep. if_false.
  zs. zs. zs. zs. zs. zs. zs. zstep. if_false.
  zs. zs. zs. zstep. if_false.
  zs. zs.
  land64.
  name_mem m1.
  tr_groupsA MUf. clear MUf.
  replace (wz (ds_lookahead X1 + -2)) with (wz (Z.of_nat (Z.to_nat (ds_lookahead X1 - 2)))) by (f_equal; lia).
  eapply evt_cut.
  { eapply (sdA_inner RT AF Σ L lo sp).
    all: first [ exact LOS | exact SPH | exact LAY | exact BEL2 | exact LV | exact FW1 | exact AM | exact MU | exact WM
               | exact GA | exact Gwin | exact Gprev | exact Ghead | assumption | lia ]. }
  cbv beta. intros ms' (v10 & v11 & v28 & v29 & m2 & -> & MUx & WMx & MUe2 & WMe2 & MI2 & GA2 & W2 & P2 & H2).
  clear MU WM GA Gwin Gprev Ghead. rename MUe2 into MU. rename WMe2 into WM. unfold sd_W in MU.
  pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_Sp _ _ LAY) as QSp. pose proof (la_Sh _ _ LAY) as QSh.
  pose proof (la_zs _ _ LAY) as QZs. pose proof (la_zp _ _ LAY) as QZp. pose proof (la_zh _ _ LAY) as QZh.
  unfold apart in QSs, QSp, QSh. unfold sh_apart in QZs, QZp, QZh.
  assert (QZs' : dl_As L + 5968 <= Z.shiftr (dl_S L) 3 + SHB \/ Z.shiftr (dl_S L) 3 + SHB + 14 <= dl_As L)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold shad in QZs; exact QZs).
  assert (QZp' : dl_Ap L + 2 * dl_ws L <= Z.shiftr (dl_S L) 3 + SHB \/ Z.shiftr (dl_S L) 3 + SHB + 14 <= dl_Ap L)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold shad in QZp; exact QZp).
  assert (QZh' : dl_Ah L + 2 * dl_hs L <= Z.shiftr (dl_S L) 3 + SHB \/ Z.shiftr (dl_S L) 3 + SHB + 14 <= dl_Ah L)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; unfold shad in QZh; exact QZh).
  transport_after_call asegs m1 m2 MUx WMx.
  tr_groupsA MUx. clear MUx WMx QSp QSh QZp' QZh' QZp QZh.
  unfold sdiR, ZSDA_OTAIL.
  destruct (P.Zd_sdloop.sdi_run_shape (Z.to_nat (ds_lookahead X1 - 2)) X1 (ds_strstart X1)) as (pv & hd & ih & ES & Lp & Lh).
  rewrite ES in GA2, W2, P2, H2, ETR |- *.
  unfold dsA_cells in GA2. dsred_in GA2. dsred_in W2. dsred_in P2. dsred_in H2. dsred.
  pose proof (av16_zlength pv (dl_ws L) ltac:(lia)) as L16p'. pose proof (av16_zlength hd (dl_hs L) ltac:(lia)) as L16h'.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m2) as MUg.
  pose proof (la_sw _ _ LAY) as Qsw. pose proof (la_sp _ _ LAY) as Qsp. pose proof (la_sh _ _ LAY) as Qsh.
  unfold apart in Qsw, Qsp, Qsh.
  zs. zstep. if_false. zs.
  zs. zstep. if_false. zs.
  zs. zstep.
  name_mem m3.
  clear Qsw Qsp Qsh QSs QZs' QZs.
  tr_groupsA MUg. clear MUg.
  rewrite ?Z2Nat.id in GA2 by lia. rewrite ?Z2Nat.id by lia.
  apply evt_done. unfold sdA_call2_post.
  do 15 eexists. do 14 eexists.
  split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [unfold sdA_frameB, sdA_slots, sdA_saved; cbn [app]; exact FR|].
  split; [exact ZSH|].
  rewrite ETR.
  split.
  - exists p1, p2, p3, resv. unfold zs_call_cells, zs_priv_cells, dl_iop. cbn [dl_S dl_As dl_NI dl_NO app]. dsred. exact ZS.
  - apply DST_iopA. constructor;
      [ do 5 eexists; unfold dsA_cells; dsred; close_cells GA2 | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt
      | exact Gblc | exact Gheap | exact Gdep
      | unfold dwin; dsred; exact W2 | unfold dprev, u16arr; dsred; exact P2 | unfold dhead, u16arr; dsred; exact H2 | exact Gpend
      | destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]; constructor; dsred;
        [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| rewrite Lp; exact l11
        | rewrite Lh; exact l12| exact l13]
      | exact LAY0 ].
Qed.
End OUT.
