(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 344 of its 382 lines of code are new or changed and 409 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_fbA.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model Z_slow_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeW RefDeflSafeLF RefDeflSafeFB LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_lmatchA Z_lmatchA2 Z_bkit Z_trees_iface Z_flushpendA2 Z_slowA_defs Z_slowA_kit Z_slowA_pass Z_slowA_hash Z_slowA_kit2 Z_slowA_kit3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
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

Ltac gXT := rewrite xor_guard by lia; gT.
Ltac pg := match goal with |- ?g => idtac g end.

Lemma fbo_fp : forall X last, flush_block_only X last = flush_pending (P.Z_slow_model.fbo2 X last).
Proof. intros X last. unfold flush_block_only, P.Z_slow_model.fbo2, P.Z_slow_model.fbo1, fb_buf, fb_len. reflexivity. Qed.

Lemma fbo2_facts : forall X last, flush_ok X last -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (P.Z_slow_model.fbo2 X last) /\ ds_lit_bufsize (P.Z_slow_model.fbo2 X last) * 4 = 65536 /\ 0 <= cs_avail_out (ds_strm (P.Z_slow_model.fbo2 X last)) < 2^31
  /\ ds_strm (P.Z_slow_model.fbo2 X last) = ds_strm (P.Z_slow_model.fbo1 X last) /\ ds_strstart (P.Z_slow_model.fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (P.Z_slow_model.fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros X last FOK LBS RAO.
  destruct (P.Z_slow_model.flush_ok_fbo X last FOK LBS) as (_ & _ & _ & _ & _ & _ & _ & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X last) as (E1 & _ & EO & EAO).
  pose proof (PF_fields _ _ (PF_tfb X (fb_buf X) (fb_len X) last)) as (_ & _ & (_ & Elb & _) & _).
  assert (ELB2 : ds_lit_bufsize (P.Z_slow_model.fbo2 X last) = 16384) by (unfold P.Z_slow_model.fbo2, P.Z_slow_model.fbo1; dsred; rewrite Elb; exact LBS).
  assert (ES2 : ds_strm (P.Z_slow_model.fbo2 X last) = ds_strm (P.Z_slow_model.fbo1 X last)) by (unfold P.Z_slow_model.fbo2; dsred; reflexivity).
  split; [|split; [lia| split; [rewrite ES2, EAO; exact RAO| split; [exact ES2| split; [exact E1| exact EO]]]]].
  unfold fp_ok. rewrite ELB2. change (16384 * 4) with 65536. cbv zeta. fold (P.Z_slow_model.fbo3 X last).
  split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|]. split; [exact RPOL| exact RTO].
Qed.

Section FA.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma A_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma A_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Lemma fbA_w1 : forall (mb : mem) (X : deflate_state) (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  flush_ok X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 ->
  evt bsegs (fun ms => exists (y14 : word),
      ms = MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 0) y14 x15 x16 x17
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                   (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                   (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
              F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))
    (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17
               (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
               (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))) F (wz SL_FBA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W FOK LBS WSX. winv_intro W. unfold slowRA, SL_FBA, SL_FBA_RA, ZA_TR_FLUSH_BLOCK, Z_slowA_hash.SH96, Z_slowA_hash.SHML, wnot in *.
  destruct (P.Z_slow_model.fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  rewrite WSX in Rss, Rla.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DST ST. open_A GA.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.

  zstep. ck3. sl. zs.
  zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia; try (change 18446744073709551615 with (Z.ones 64) in KS; rewrite Z.land_ones in KS by lia).
  -
    assert (NEG : ds_block_start X < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_strstart X) 4294967295) with (ds_strstart X) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. zstep.
    first [rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep.
    apply evt_done. eexists. unfold bufvA. rewrite (EBN NEG), ELEN.
    replace (wz (ds_strstart X + - Z.land (ds_block_start X) 18446744073709551615)) with (wz (ds_strstart X - ds_block_start X))
      by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia).
    reflexivity.
  -
    assert (POS : 0 <= ds_block_start X) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    open_win Gwin.
    zstep. zstep. sl. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
    replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. gF. zstep. zstep. zstep. gX.
    zstep. zstep. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_strstart X) 4294967295) with (ds_strstart X) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep. zstep. zstep.
    first [rewrite (sub_guardB_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gT.
    zstep. zstep. zstep.
    apply evt_done. eexists. unfold bufvA. rewrite (EBP POS), ELEN.
    replace (ds_strstart X + - ds_block_start X) with (ds_strstart X - ds_block_start X) by lia.
    reflexivity.
Qed.

Lemma fbA_w2 : forall (mb : mem) (X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X1 m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X1 <= 65536 ->
  evt bsegs (fun ms => exists (m' : mem),
      ms = MS (mkR (wz SL_FPA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                   (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bsegs)
      /\ WI mb (set_block_start X1 (ds_strstart X1)) m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
             (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz SL_FBA_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rss. winv_intro W. unfold SL_FBA_RA, SL_FPA_RA, ZA_FLUSH_PENDING, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  open_DST ST. open_A GA.

  (* 1.4 0x90d68: lb a0,0(s11); bnez; lbu a0,0(s3); bnez; lwu a0,0(s1); ld s4,176(sp) (NEW: s); srl s3,s4,3;
     sd a0,152(s4); add s3,s3,s0; lbu; bnez; ld a0,0(s4); jal flush_pending *)
  zstep. sl. zstep. sl. zs. zstep. zstep. zs. zstep. zstep. sl. zs.
  zstep.
  tr_groupsA MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma fbA_w3 : forall (mb : mem) (Xf : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb Xf m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= cs_avail_out (ds_strm Xf) < 2^31 ->
  evt bsegs (fun ms => exists (y11 : word),
      (cs_avail_out (ds_strm Xf) = 0
       /\ ms = MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                        (wz 0) y11 a2 a3 a4 a5 a6 a7
                        (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                        (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                        (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                   F (wz SL_EPI) fc None m (seg_rom bsegs))
      \/ (cs_avail_out (ds_strm Xf) <> 0
       /\ ms = MS (slowRA L sp gp tp t0 t1 t2 (wz (cs_avail_out (ds_strm Xf))) y11 a2 a3 a4 a5 a6 a7
                           (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                           (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)))
                   F (wz SL_HEAD) fc None m (seg_rom bsegs)))
    (MS (mkR (wz SL_FPA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
             (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz SL_FPA_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W Rao. winv_intro W. unfold slowRA, SL_FPA_RA, SL_HEAD, SL_EPI, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart in QSs.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_A GA.

  (* 1.4 0x90d9c: lbu a0,0(s3); bnez; ld a0,0(s4); ld t4 / t5 / t6 / ra (4 reloads); beqz; and; bnez; mv t3,s4 (NEW);
     add a0,a0,32; its shadow; beqz a1 (taken, SL_AVJ) *)
  zstep. sl. zs. zstep. zstep. zstep. zstep.
  gF. zstep. al8 (dl_S L). gF. zstep. zstep. ck3. zstep. if_true.
  zs.
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - apply evt_done. eexists. right. split; [lia| reflexivity].
  - zstep. apply evt_done. eexists. left. split; [lia|]. rewrite KB. reflexivity.
Qed.
End FA.

Section FAG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation SI := (SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma slowA_fbA : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = 16384 -> ds_w_size X = 32768 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', cs_avail_out (ds_strm (flush_block_only X 0)) = 0 -> SKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' (k + ZA_TRFB_COST) 0 (flush_block_only X 0)) ->
  (forall Σ', cs_avail_out (ds_strm (flush_block_only X 0)) <> 0 -> SKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' (k + ZA_TRFB_COST) SL_HEAD (flush_block_only X 0)) ->
  KSA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k X.
Proof.
  intros T Σc k X FOK FE LBS WSX RAO ROOMF CRED KRET KHEAD. unfold KSA. intros x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof LO as G_LO'. unfold ZA_SLOW_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (de_live _ _ _ _ _ _ ENV) as LV. pose proof (de_low _ _ _ _ _ _ ENV) as LOW. pose proof (de_top _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).

  destruct (P.Z_slow_model.fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (fbo2_facts X 0 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  set (X1 := P.Z_slow_model.fbo1 X 0) in *. set (X2 := P.Z_slow_model.fbo2 X 0) in *.
  assert (EX2 : X2 = set_block_start X1 (ds_strstart X1)) by reflexivity.
  assert (EXF : flush_block_only X 0 = flush_pending X2) by apply fbo_fp.

  pose proof (fbA_w1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 F fc m zp1 zp2 zp3 zresv AM W0 FOK LBS WSX) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y14 & ->) & Hc1'). clear Hc1.

  apply (TRFBLK Σc PMc (wz SL_FBA_RA) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
           (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 0) y14 x15 x16 x17
           (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
           (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
           (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168))
           F fc m L X (fb_buf X) (fb_len X) 0 lo FDO MST eq_refl eq_refl).
  - unfold bufvA. destruct (fb_buf X); reflexivity.
  - reflexivity.
  - reflexivity.
  - split; [exists zp1, zp2, zp3, zresv; exact ZS| exact ST].
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_TRFB_STACK, RT_STACK. lia.
  - exact CRED.
  - exact BI.
  - exact FBS.
  - exact FE.
  - exact BOK.
  - unfold fb_len. apply wrap64_range.
  - lia.
  - exact (fc_ok fc).
  - exact Hc1'.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & DREP1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold SL_FBA_RA in Hc2'. rewrite (ret_pc_even 0xa7634) in Hc2' by lia.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPos, SEPob, SEPoS, SEPzo.
    pose proof (SINVA_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST X X1 m m1
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H2 (conj H3 (conj H7 I)))); clear - H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - Hx G_LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - Hx NO0 G_LO' SEPos SEPob SEPoS; repeat split; lia)
                  ST1 ZS1 EO) as SINV1.
    pose proof RA as (ART1 & MI1 & WM1 & STK1).
    pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1) as AM1.
    pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1) as W1.
    pose proof SAME' as (EL' & EF' & ESP' & ECR'). pose proof SAME as (EL & EF & _ & _).
    assert (LV' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; exact (LV cc Hcc)).
    assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by exact (de_low _ _ _ _ _ _ (proj1 (proj2 SINV1))).

    pose proof (fbA_w2 RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW'
                  m1 X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F1 fc1 m1 zq1 zq2 zq3 zqv AM1 W1 ltac:(lia)) as W.
    walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m2 & -> & W2) & Hc3'). clear Hc3.
    rewrite <- EX2 in W2.
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
    pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).

    apply (FLP Σ' PMc (wz SL_FPA_RA) (wz (sp_ + -368)) gp (wz TP_A) t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
             (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6
             F1 fc1 m2 L X2 rest0 (zlength inp) lo FDO MST eq_refl eq_refl).
    + split; [do 4 eexists; exact ZS2| exact ST2].
    + exact OUT2.
    + rewrite EU. exact ENV2.
    + rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
    + unfold ZA_FP_COST. pose proof (de_art _ _ _ _ _ _ ENV2) as ART2. lia.
    + rewrite EU. unfold dlay_below in *. lia.
    + eapply dio_sep_lower; [| exact IO]. rewrite EU. lia.
    + destruct ONO as [E0|IC]; [left; exact E0| right; rewrite EL', EL; exact IC].
    + exact FP2.
    + exact LB2.
    + exact RAO2.
    + rewrite <- EXF. exact ROOMF.
    + exact (fc_ok fc1).
    + exact Hc3'.
    + intros c4 (Σ'' & Hc4 & SAME''). clear Hc3'.
      destruct (ASTA_unpack RT Σ'' _ _ c4 Hc4) as (ms4 & (v' & m3 & RST' & RA' & PRES' & DREP3 & DOUT3) & Hc4'). clear Hc4.
      destruct RST' as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU in RA', PRES'. unfold SL_FPA_RA in Hc4'. rewrite (ret_pc_even 0xa7668) in Hc4' by lia.
      rewrite <- EXF in DREP3, DOUT3.
      destruct DREP3 as [(zr1 & zr2 & zr3 & zrv & ZS3) ST3].
      pose proof (SINVA_callo RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO Σ' Σ'' (k + ZA_TRFB_COST) ZA_FP_COST X2 (flush_block_only X 0) m2 m3
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV2 RA' SAME'' PRES'
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fp_W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _);
                          refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))); clear - H1; lia)
                    ltac:(intros x Hx; unfold fp_W; cbn [outside]; clear - Hx G_LO' Bs Bb BS NO0 SEPos SEPob SEPoS BEL; unfold dlay_below in *; repeat split; lia)
                    ST3 ZS3 DOUT3 ROOMF) as SINV3.
      replace (k + ZA_TRFB_COST + ZA_FP_COST) with (k + ZA_TRFB_COST) in SINV3 by (unfold ZA_FP_COST; lia).
      pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV3) as AM3.
      pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV3) as W3.
      pose proof SAME'' as (EL'' & EF'' & _ & _).
      assert (LV'' : forall cc, In cc (dchunks L) -> In cc (rt_live RT Σ'')) by (intros cc Hcc; rewrite EL'', EL'; exact (LV cc Hcc)).
      assert (LOW'' : rt_sp0 RT Σ'' - STACK_WIN <= lo) by exact (de_low _ _ _ _ _ _ (proj1 (proj2 SINV3))).
      assert (RAOF : 0 <= cs_avail_out (ds_strm (flush_block_only X 0)) < 2^31).
      { pose proof (P.Z_slow_frame.fbo_avail_out X 0 FOK LBS RAO). lia. }

      pose proof (fbA_w3 RT AF Σ'' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV'' LOW''
                    m3 (flush_block_only X 0) u0 u1 u2 v' b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m3 zr1 zr2 zr3 zrv AM3 W3 RAOF) as W.
      walk_cps W c4 Hc4' Σ'' MST. intros c5 Hc5. clear Hc4'.
      destruct (ASTA_unpack RT Σ'' _ _ c5 Hc5) as (ms5 & (y11 & [[A0 ->]|[A0 ->]]) & Hc5'); clear Hc5.
      * eapply (KRET Σ'' A0); [exact SINV3| exact Hc5'].
      * eapply (KHEAD Σ'' A0); [exact SINV3| exact Hc5'].
Qed.
End FAG.
