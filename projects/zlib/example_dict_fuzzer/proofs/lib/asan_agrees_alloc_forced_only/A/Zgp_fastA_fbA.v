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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_slow_kit Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require DeflateOverlay RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZAp_trkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_trees_iface Zp_defl_iface Zp_slowA_defs Zp_slowA_pass Zgp_defl_iface2A Zgp_fastA_defs Zgp_fastA_kit.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.ZA_kit.shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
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

Section FA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (jf : list byte).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVF L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 jf).
Lemma A_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma A_INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRF, FRMF, fastA_slots, slowA_saved in FRL; cbn [app] in FRL.

Variable X : deflate_state.
Hypothesis FOK : flush_ok X 0.
Hypothesis LBS : ds_lit_bufsize X = dl_lb L.
Hypothesis WSX : ds_w_size X = dl_ws L.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis ROOMF : (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat.
Let X1 := P.Zp_slow_model.fbo1 X 0.
Let X2 := P.Zp_slow_model.fbo2 X 0.
Let d1 := P.Zp_slow_model.fbo3 X 0.
Let flen := fp_len d1.
Let bufv : Z := match DeflateOverlay.fb_buf X with Some off => dl_Aw L + off | None => 0 end.

Lemma fbA_w1 : forall (mb : mem) (x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x20 x29 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists y18 : word, ms = MS (mkR (wz FA_FBA_RA) (wz (sp + -320)) gp tp (wz (dl_As L + 80)) x6 (wz (dl_As L + 144))
                                (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152))
                                (wz (dl_As L)) (wz bufv) (wz (DeflateOverlay.fb_len X)) (wz 0) x14 x15 x16 (wz (dl_As L + 5888))
                                y18 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x20
                                x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB)
                                (wz (dl_As L + 140)) x29 (wz (dl_As L + 88)) x31)
                           F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))
    (MS (fastRA L sp gp tp x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 (SH96r L) (SH172r L) x20 x29 x31) F (wz FA_FBA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros AM W. winv_intro W. unfold fastRA, FA_FBA, FA_FBA_RA, ZA_TR_FLUSH_BLOCK, SH96r, SH172r in *.
  destruct (P.Zp_slow_model.fbo_buf_ok X 0 FOK WSX ltac:(pose proof (dlayA_sizes haI L LAY); lia)) as (BOK & ELEN & EBP & EBN).
  destruct (P.Zp_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  unfold slow_W in MU, AM |- *.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. sl. zstep.
  eapply (evt_cut asegs (fun ms' => exists (y12 y18 : word), ms' =
     MS (mkR (wz (dl_As L + 128)) (wz (sp + -320)) gp tp (wz (dl_As L + 80)) x6 (wz (dl_As L + 144)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152))
             (wz (ds_block_start X)) (wz bufv) y12 x13 x14 x15 x16 (wz (dl_As L + 5888)) y18 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x20
             x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB)
             (wz (dl_As L + 140)) x29 (wz (dl_As L + 88)) x31)
        F (wz 0x906d0) fc None m (seg_rom asegs))).
  { zstep. if_cases KB; zify_cond KB; rewrite ?signed_wz, ?unsigned_lit in KB by lia.
    -
      assert (NEG : ds_block_start X < 0) by (clear - KB RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. sl.
      replace (wz 0) with (wz bufv) at 1 by (subst bufv; rewrite (EBN NEG); reflexivity).
      apply evt_done. do 2 eexists. reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (clear - KB RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. sl. zstep. zstep. zstep. zstep. zstep. zstep. slT.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz bufv)
        by (subst bufv; rewrite (EBP POS); change 4294967295 with (Z.ones 32); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (y12 & y18 & ->).
  zs. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => lazymatch R with context [wz (?pre + - ?e)] =>
    replace (wz (pre + - e)) with (wz (DeflateOverlay.fb_len X)) by (apply Z_to_bv_eqm; rewrite ELEN; change 4294967295 with (Z.ones 32); rewrite ?Z.shiftr_shiftl_l, ?Z.land_ones by lia; Z.div_mod_to_equations; lia) end end.
  apply evt_done. eexists. reflexivity.
Qed.

Definition fbAR (x1 x5 x7 x9 x10 x11 x12 x17 x19 x25 x26 x28 x30 y6 y13 y14 y15 y16 y29 y31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -320)) gp tp x5 y6 x7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) x9 x10 x11 x12 y13 y14 y15 y16 x17
      (wz (dl_As L)) x19 (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (dl_S L + 32))
      x25 x26 (wz SHB) x28 y29 x30 y31.

Lemma fbA_w2 : forall (mb : mem) (x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m2 : mem) (y6 y11 y12 y13 y14 y15 y16 y29 y31 : word) (F' : bvmap 5 word) (fc' : bv 32),
      ms = MS (fbAR (wz (dl_As L + 128)) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L)) (wz (cs_avail_out (ds_strm X1))) y11 y12 (wz (dl_As L + 5888))
                    (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
                    y6 y13 y14 y15 y16 y29 y31)
              F' (wz 0x90784) fc' None m2 (seg_rom asegs)
      /\ WI mb d1 m2 zp1 zp2 zp3 zresv)
    (MS (mkR (wz FA_FBA_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152)) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x20
             x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB) x28 x29 x30 x31)
        F (wz FA_FBA_RA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros AM W. winv_intro W. unfold FA_FBA_RA, fbAR in *.
  destruct (P.Zp_slow_model.fbo_buf_ok X 0 FOK WSX ltac:(pose proof (dlayA_sizes haI L LAY); lia)) as (BOK & ELEN & EBP & EBN).
  destruct (P.Zp_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  destruct (P.Zp_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Zp_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO. fold X2 in BI9.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Zp_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Sb _ _ LAY) as QSb. pose proof (la_zb _ _ LAY) as Qzb.
  unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + (dl_lb L * 4))] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  open_DST ST. open_A GA.

  zstep. sl. zstep. sl. zs. zstep. zs. zstep. zstep. sl.

  zstep. zstep. ck3. sl. zstep. zstep. zstep. zstep.
  tr_groupsA MUf1. clear MUf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DST haI asegs mm L X2) end.
  { subst X2. unfold P.Zp_slow_model.fbo2. fold X1.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Zp_slow_kit.close_lens_set LENS | exact LAY0]. }
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  call (TRFB Σ L X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI9. } 1:{ exact PB10. } 1:{ reflexivity. }
  change (tr_flush_bits X2) with d1 in POST. rewrite EU in PC. name_mem mC.
  pose proof POST as STd. open_DST POST. open_A GA.

  zstep. ck3. sl.
  zstep. ck3.
  zs.
  zstep. zstep. zstep. zstep. zstep. zstep. sl.
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  {
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X1) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - assert (EF : flen = cs_avail_out (ds_strm X1)) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
      zstep. apply evt_done. rewrite EF. reflexivity. }
  intros ms' ->. clear EL.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos _ _ _ SEPob SEPoS _ _]. unfold apart in SEPos, SEPob, SEPoS.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  apply evt_done. do 12 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [exact FRL|].
  split; [exact STd|].
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.

Lemma fbA_w2z : forall (y6 y11 y12 y13 y14 y15 y16 y29 y31 : word) (F : bvmap 5 word) (fc : bv 32) (m2 : mem),
  flen = 0 ->
  evt asegs (fun ms => ms = MS (fbAR (wz (dl_As L + 128)) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L)) (wz (cs_avail_out (ds_strm X1))) y11 y12 (wz (dl_As L + 5888))
                                     (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
                                     y6 y13 y14 y15 y16 y29 y31) F (wz FA_FBA_J) fc None m2 (seg_rom asegs))
    (MS (fbAR (wz (dl_As L + 128)) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L)) (wz (cs_avail_out (ds_strm X1))) y11 y12 (wz (dl_As L + 5888))
              (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
              y6 y13 y14 y15 y16 y29 y31) F (wz 0x90784) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m2. intros F0. unfold fbAR, FA_FBA_J in *. rewrite F0. zstep. if_true. apply evt_done. reflexivity.
Qed.

Lemma fbA_w2m : forall (mb : mem) (y6 y11 y12 y13 y14 y15 y16 y29 y31 : word) (F : bvmap 5 word) (fc : bv 32) (m2 : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  0 < flen ->
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb d1 m2 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => ms = MS (fbAR (wz FA_MCA_RA) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L))
                                     (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen) (wz (dl_As L + 5888))
                                     (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
                                     y6 y13 y14 y15 y16 y29 y31) F (wz e_asan_memcpy) fc None m2 (seg_rom asegs))
    (MS (fbAR (wz (dl_As L + 128)) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L)) (wz (cs_avail_out (ds_strm X1))) y11 y12 (wz (dl_As L + 5888))
              (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
              y6 y13 y14 y15 y16 y29 y31) F (wz 0x90784) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros FP AM W. winv_intro W. unfold fbAR, FA_MCA_RA, e_asan_memcpy in *.
  destruct (P.Zp_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Zp_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Zp_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos _ _ _ SEPob SEPoS _ _]. unfold apart in SEPos, SEPob, SEPoS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  rewrite ES in ZS. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (u8arr_bound asegs m2 _ _ OUT) as OB. rewrite (outv_length rest0 (ds_strm d1) (unbox _ ROOM)) in OB. rewrite ES in ROOM, OUT.
  open_DST ST. open_A GA.
  zstep. brF.
  zstep. ck3. sl.
  zstep. ck3. sl.
  zs. zs.
  zstep. zstep. rewrite ?Z.mod_small by lia.
  apply evt_done. reflexivity.
Qed.

Lemma fbA_w3 : forall (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : bv 32) (me2 : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs me2 -> (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMF L flush jf s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (z6 z10 z11 z12 z13 z14 z15 z16 z29 z31 : word),
      ms = MS (fbAR (wz (dl_As L + 128)) (wz (dl_As L + 80)) (wz (dl_As L + 144)) (wz (dl_As L)) z10 z11 z12 (wz (dl_As L + 5888))
                    (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz flen) (wz (dl_As L + 140)) (wz (dl_As L + 88))
                    z6 z13 z14 z15 z16 z29 z31) F (wz FA_FBA_J) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMF L flush jf s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (fbAR (wz FA_MCA_RA) y5 y7 (wz (dl_As L)) y10 y11 y12 y17 (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz flen) y28 y30
              y6 y13 y14 y15 y16 y29 y31)
        F (wz FA_MCA_RA) fc None me2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until h5. intros FP MI AM2 FRL ZS ZSH GA. unfold fbAR, FA_MCA_RA, FA_FBA_J, FRMF, fastA_slots, slowA_saved in *. cbn [app] in FRL.
  destruct (P.Zp_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Zp_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Zp_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zstep. zs.
  zstep. zstep. zs.
  ck3. sl. zs. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. sl.
  zs. zs. zs.
  zstep. sl. zs. zstep. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Zp_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. ck3. sl. zstep. sl. zs. zs.
    apply evt_done. do 11 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Zp_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.

Lemma fbA_wx : forall (mb : mem) (Y : deflate_state) (x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x22 x23 x24 x25 x26 x29 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m zp1 zp2 zp3 zresv -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  evt asegs (fun ms => exists y11 : word,
      ms = MS (mkR (wz (dl_As L + 128)) (wz (sp + -320)) gp tp (wz (dl_As L + 80)) x6 (wz (dl_As L + 144)) x8 (wz (dl_As L + 152)) (wz (cs_avail_out (ds_strm Y))) y11 x12 x13 x14 x15 x16 (wz (dl_As L + 5888))
                   x18 x19 x20 (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB)
                   (wz (dl_As L + 140)) x29 (wz (dl_As L + 88)) x31)
              F (wz (if cs_avail_out (ds_strm Y) =? 0 then FA_EPI else FA_HEAD)) fc None m (seg_rom asegs))
    (MS (mkR (wz (dl_As L + 128)) (wz (sp + -320)) gp tp (wz (dl_As L + 80)) x6 (wz (dl_As L + 144)) x8 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 (wz (dl_As L + 5888))
             x18 x19 x20 (wz (Z.shiftr (dl_As L) 3 + SHB)) x22 x23 x24 x25 x26 (wz SHB) (wz (dl_As L + 140)) x29 (wz (dl_As L + 88)) x31)
        F (wz FA_FBA_J) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros AM W RAOY. winv_intro W. unfold FA_FBA_J, FA_EPI, FA_HEAD in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  open_DST ST. open_A GA.
  zstep. sl. zstep. zstep. zstep. ck3.
  zstep. zstep. zstep. zstep. zstep. sl.
  zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (cs_avail_out (ds_strm Y) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). apply evt_done. eexists. reflexivity.
  - replace (cs_avail_out (ds_strm Y) =? 0) with true by (symmetry; apply Z.eqb_eq; lia). zstep. apply evt_done. eexists. reflexivity.
Qed.
End FA.
