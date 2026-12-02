(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_dist1.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_dist1.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_dist1.v from live:BOBB/Z_slowA_dist1.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 1bbeda6b5f8b0bef0ec58bc3f7fc2489 *)
(* [comment removed for export] *)
(* B 1.4 (                    ,           s1; DEV over             's frozen              defs / kit and its hash
   625411e6): deflate_slow's dist head re-walked on the 1.4 image,         (SL_DIST) ..         (1.3.1:         ..
          ), by the shape map         and        's              The entry state is the one the 1.4 code leaves at SL_DIST
   on both decide paths (symx from hash's ELM state at        ): s4 = s + 172 >> 3, s5 = shadow (s + 164), s6 = s + 112
   >> 3, s7 = s + 88 >> 3, s8 = shadow (s + 184), s10 = hash's SH96 (1.3.1: s), a4 = prev_length, a5 = s + 160; the
   frame's scratch slots 144 / 152 / 160 / 192 / 216 hold s + 120 >> 3, s + 128 >> 3, s + 144 >> 3, hash's SHML, s + 140
   >> 3 (as hash 1.4's ELM).  1.4 reloads s4 / s3 / s10 from slots 144 / 160 / 152 and reads s + 180 from slot 200
   (1.3.1: t6); length_code / dist_code are reached pc-relative (no GOT load); the freq store of dyn_ltree comes before
   the shifts of the distance, and a0 already holds dist_code at the exit         (KT1A). *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_lmatchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_lmatchA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Lemma dist_reg64_facts : forall ss pm, 0 <= ss <= 65536 -> 0 <= pm < 2^32 ->
  0 <= ss + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615 < 2^65
  /\ (ss + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615) mod 2^32 = (ss - 1 - pm) mod 2^32.
Proof.
  intros ss pm Hss Hpm.
  assert (Rx : 0 <= bv_unsigned (sx32 (wz pm)) < 2^64) by (pose proof (bv_unsigned_in_range 64 (sx32 (wz pm))) as R; unfold bv_modulus in R; cbn in R; lia).
  rewrite (zb_lxor_ones _ Rx).
  assert (E : bv_unsigned (sx32 (wz pm)) mod 2^32 = pm mod 2^32).
  { unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
    Z.div_mod_to_equations. lia. }
  remember (bv_unsigned (sx32 (wz pm))) as u eqn:Eu. clear Eu.
  change (2 ^ 32) with 4294967296 in *. change (2^65) with 36893488147419103232. change (2^64) with 18446744073709551616 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1w : forall dv e, 0 <= dv -> dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (dv mod 18446744073709551616)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e Hdv E.
  assert (EW : bv_wrap 32 (dv mod 18446744073709551616) = e mod 2^32).
  { unfold bv_wrap, bv_modulus. cbn [Z.of_N]. change (2^32) with 4294967296 in *. rewrite <- E.
    Z.div_mod_to_equations. nia. }
  rewrite EW. pose proof (Z.mod_pos_bound e (2^32) ltac:(lia)) as R.
  assert (RS : 0 <= Z.shiftr (e mod 2^32) 8 < 2^24) by (rewrite Z.shiftr_div_pow2 by lia; change (2^32) with 4294967296 in *; change (2^8) with 256; change (2^24) with 16777216; Z.div_mod_to_equations; lia).
  rewrite bv_swrap32_id by lia. rewrite unsigned_lit by lia.
  unfold wrap8, wrap16, wrap32. change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_dd64 : forall dv e, 0 <= dv -> dv mod 2^32 = e mod 2^32 ->
  ((dv + -1) mod 18446744073709551616) mod 65536 = (e + -1) mod 2^16.
Proof.
  intros dv e Hdv E. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536.
  Z.div_mod_to_equations. nia.
Qed.

Lemma shl48_eqm : forall x d, 0 <= x -> x mod 65536 = d -> wz (Z.shiftl x 48) = wz (d * 281474976710656).
Proof.
  intros x d Hx E. apply Z_to_bv_eqm. rewrite Z.shiftl_mul_pow2 by lia. change (2^48) with 281474976710656. change (2^64) with 18446744073709551616.
  rewrite <- E. Z.div_mod_to_equations. nia.
Qed.

Section D1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma D_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma D_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma D_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Lemma D_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma D_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

(** B 1.4: the state at        , after the dyn_ltree freq store and the distance shifts; a0 = dist_code *)
Definition KT1A (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb (sdist1 X) m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                         (wz Z_DIST_CODE) (wz (ds_strstart X)) (wz (ds_lookahead X)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz (sdist_D X)) (wz (sdist_D X * 281474976710656))
                         x16 x17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96
                         (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB))
                         (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                    F (wz 0x9342c) fc None m (seg_rom bosegs)).

Lemma slowA_tdist1 : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  strip_inv X -> 3 <= ds_prev_length X -> 1 <= ds_lookahead X <= 65536 -> ds_w_size X = wsG -> ds_lit_bufsize X = lbG ->
  KT1A Q mb X ->
  evt bosegs Q (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (dl_As L + 160)) x16 x17 x19
                      (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                      (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) SH96 x27)
                 F (wz SL_DIST) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV PL3 RLA WS LBS HK. winv_intro W. unfold slowRA, SL_DIST, Z_slowA_hash.SH96, Z_slowA_hash.SHML, wnot in *. unfold KT1A in HK.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). destruct (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof D_INs as INs. pose proof D_INw as INw. pose proof D_INb as INb. pose proof D_ORlc as ORlc. pose proof D_ORdc as ORdc. unfold Z_LENGTH_CODE in ORlc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_pendGs Gpend. open_ct Glt.
  pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  (* 1.4                       ; lb; bnez *)
  zstep. zstep. sl.
  (* ld a0,208(sp); lb a2; lw a1,0(s1); ld a0,168(sp); ld s4,144(sp) (NEW at 1.4); bnez a2 *)
  zstep. zstep. zs. zstep. zstep. sl.
  (* lb a5,0(s5); ld a2,200(sp) (NEW: s + 180, 1.3.1 t6); lw a2,0(a2); bnez a5 *)
  zstep. zstep. zs. sl.
  (* srl a6,ra,3; add; lbu a3; beqz a3 (taken) *)
  ck3. zstep. if_true.
  (* mv s5,s10; srl a3,t5,3; add; lb t1; ld a7,0(ra); lw a5,0(a0); ld s3,160(sp); ld s10,152(sp) (both NEW); bnez t1 *)
  zstep. ck3. zs. zs. zstep. zstep. sl.

  (* lwu a0,0(t5); add t0; add a0; sw t0,0(t5) (1.3.1's three slot reloads follow here; at 1.4 they came above) *)
  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  zstep. zstep.

  destruct (dist_reg64_facts (ds_strstart X) (ds_prev_match X) ltac:(lia) Rpm) as [Rdv Edv].
  remember (ds_strstart X + Z.lxor (bv_unsigned (sx32 (wz (ds_prev_match X)))) 18446744073709551615) as dv eqn:Edvdef.
  clear Edvdef. apply P.Z_slow_kit.box in Edv.
  pb_store Gpend (ds_pending_buf X) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X) (wrap8 (sdist X)) ltac:(unfold sdist; apply P.Z_slow_kit.tally_b0; exact (unbox _ Edv)).

  zstep. zstep. if_true. zstep. zs. sl. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  zstep.

  pb_store Gpend (arr_set (ds_pending_buf X) (lbG + ds_sym_next X) (wrap8 (sdist X))) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (sdist X) 8)) ltac:(unfold sdist; apply tally_b1w; [lia| exact (unbox _ Edv)]).

  zstep. zstep. if_true. zstep. zs. sl. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  (* 1.4: add a7,a4,-3 (moved up); auipc a6; zext.b a4,a7; add a6,a6,1272: length_code pc-relative, no GOT load *)
  zstep. zstep. zstep. zstep.
  replace (Z.land (ds_prev_length X + -3) 255) with (wrap8 (ds_prev_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_prev_length X - 3) < 256) by (apply wrap8_range).
  zstep. try rewrite (zb_lxor_ones 143328) by lia.

  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (lbG + ds_sym_next X) (wrap8 (sdist X))) (lbG + ds_sym_next X + 1) (wrap8 (Z.shiftr (sdist X) 8)))
    (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X + 2) (wrap8 (wrap8 (ds_prev_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  gF. zstep.
  ck3. sl.
  match goal with MIx : mem_inv bosegs _ |- _ =>
    pose proof (u8ro_read bosegs _ Z_LENGTH_CODE (av8 length_code_a 256) (wrap8 (ds_prev_length X - 3)) _ (wa (Z_LENGTH_CODE + wrap8 (ds_prev_length X - 3))) (rod_length_code _ MIx)
                  (av8_nth length_code_a 256 (wrap8 (ds_prev_length X - 3)) ltac:(lia)) ltac:(lia) eq_refl) as RDlc end.
  unfold Z_LENGTH_CODE in RDlc.
  pose proof (length_code_range (wrap8 (ds_prev_length X - 3)) Rlc) as Rcode.
  remember (arr_get length_code_a (wrap8 (ds_prev_length X - 3))) as lcode eqn:Elcode.
  zs. clear RDlc. cbv beta. rewrite (bv8_small lcode) by lia.
  zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. zstep. brF.
  zstep. zstep.

  replace (wz (dl_As L + 212 + (lcode + 257) * 4)) with (wz (dl_As L + 212 + 4 * lcode + 1028)) by (f_equal; lia).
  ck3. sl.
  pose proof (u16arr_read bosegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.

  (* 1.4: add a5,a5,-1; add a4,a4,1; sh a4,0(a0) (the dyn_ltree freq store, before the distance shifts) *)
  zstep. zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).

  (* auipc a0; sll a5,a5,0x30 *)
  zstep. zstep.
  rewrite (shl48_eqm ((dv + -1) mod 18446744073709551616) (sdist_D X) ltac:(Z.div_mod_to_equations; lia)
             ltac:(rewrite (tally_dd64 dv (ds_strstart X - 1 - ds_prev_match X) ltac:(lia) (unbox _ Edv)); unfold sdist_D; f_equal; lia)).
  assert (Rdd : 0 <= sdist_D X < 65536) by (unfold sdist_D; apply Z.mod_pos_bound; lia).
  (* srl a4,a5,0x30; add a0,a0,528 (a0 = dist_code) *)
  zstep.
  replace (Z.shiftr (sdist_D X * 281474976710656) 48) with (sdist_D X) by (rewrite Z.shiftr_div_pow2 by lia; change (2^48) with 281474976710656; rewrite Z.div_mul by lia; reflexivity).
  zstep.

  tr_groupsAGs MUf.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_Sb _ _ _ _ _ LAY) as QSb. unfold apart in QSs, QSb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (Z_slowA_pass.fine_passiveD L inp rest0 lo sp SPH LAY BEL IO _ m mm _ _ _ _ _ MUf ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia) (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2];
    assert (W2 : WI mb (sdist1 X) mm (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                   (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv) end.
  { subst lcode. unfold sdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - constructor; [exn_5; exact GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }

  eapply HK. exact W2.
Qed.
End D1.
Arguments KT1A : clear implicits.
