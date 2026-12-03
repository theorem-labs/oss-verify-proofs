(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_dist2.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_dist2.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_dist2.v from live:BOBB/Z_slowA_dist2.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 7b01cc50517ac656a8a4c116b3e6fc7c *)
(* [comment removed for export] *)
(* B 1.4 (                    ,           s1; DEV over             's defs / kit d1): the rest of deflate_slow's dist
   path re-walked on the 1.4 image by the shape map         and        's             tdist2         .. SL_INS        
   (dist_code's index by `bgeu a6,a4` at 1.4, a0 = dist_code from KT1A, no GOT load; s + 180 read from slot 200), the
   insert loop SL_INS .. SL_INSX         (s + 144 from slot 256; s + 120 >> 3 / s + 112 >> 3 kept in s4 / s6 instead of
   reloaded from the frame; the loop's             ), and the exit SL_INSX .. SL_FBA / SL_HEAD.  The junk words are the
   ones Z_slowA_hash 1.4's ELM leaves (s + 120 / 128 / 144 >> 3, SHML, s + 140 >> 3) and s5 holds hash's SH96 (s10's
   value at SL_DIST); insRA and the exit state are the 1.4 registers. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_dist1.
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
(* B 1.4: W5BR/G/Z_slowA_hash's st16 (the u16 store into the prev / head arrays), body for body, now that this text no
   longer Requires Z_slowA_hash *)
Local Ltac st16 ARR a n A idx v EQ :=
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

Section D2.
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
Lemma E_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma E_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma E_INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma E_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma E_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

(** B 1.4: the state at SL_INS (       ) and around the insert loop (symx from KT1A): s0 = SHB, s3 / s4 / s5 / s6 / s7 =
    s + 144 / 120 / 96 / 112 / 88 >> 3, s8 = shadow (s + 184), s10 = s + 128 >> 3, s11 = shadow (s + 172) *)
Definition insRA (T : deflate_state) (mi : Z) (v13 v14 : word) (x5 x6 x7 x10 x11 x16 x17 : word) : bvmap 5 word :=
  mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
      x10 x11 (wz (ds_strstart T + 1)) v13 v14 (wz mi) x16 x17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96
      (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB))
      (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)).

Definition KINSA (Q : machine_state -> Prop) (mb : mem) (T : deflate_state) (mi : Z) (v13 v14 : word) : Prop :=
  forall (x5 x6 x7 x10 x11 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb T m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (insRA T mi v13 v14 x5 x6 x7 x10 x11 x16 x17) F (wz SL_INS) fc None m (seg_rom bosegs)).

Lemma slowA_tdist2 : forall (Q : machine_state -> Prop) (mb : mem) (S : deflate_state) (dd : Z)
    (x5 x6 x7 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb S m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= dd < 32768 ->
  0 <= ds_strstart S <= 2 * wsG -> 1 <= ds_lookahead S <= 65536 -> 3 <= ds_prev_length S <= 258 -> ds_prev_length S - 1 <= ds_lookahead S ->
  3 <= ds_strstart S + ds_lookahead S <= 2 * wsG -> 0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  KINSA Q mb (dist2_st (sdist2 S (d_code dd))) (ds_strstart S + ds_lookahead S - 3) (wz (ds_sym_next S)) (wz (ds_sym_end S)) ->
  evt bosegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                       (wz Z_DIST_CODE) (wz (ds_strstart S)) (wz (ds_lookahead S)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz dd) (wz (dd * 281474976710656))
                       x16 x17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96
                       (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB))
                       (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                  F (wz 0x9342c) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rdd Rss Rla Rpl PLLA RSL Rsn Rse Rdfc HK. winv_intro W. unfold KINSA, insRA, SL_INS, Z_slowA_hash.SH96, Z_slowA_hash.SHML, wnot in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (lnag_dtf _ LENS) as Ldtf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  assert (R48 : 0 <= dd * 281474976710656 < 2^64) by lia.
  (* 1.4                                (dd <= 255: a4 is the index already; else a4 := 256 + (dd >> 7)); a0 holds
     dist_code since KT1A (no GOT load) *)
  zstep.
  eapply (evt_cut bosegs (fun ms' => exists y15 : word, ms' =
     MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                       (wz Z_DIST_CODE) (wz (ds_strstart S)) (wz (ds_lookahead S)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB))
                       (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) y15
                       (wz 255) x17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96
                       (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB))
                       (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
        F (wz 0x9343c) fc None m (seg_rom bosegs))).
  { zstep. if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    -
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) at 1 by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. eexists. reflexivity.
    -
      zstep. zstep.
          replace (wz (Z.shiftr (dd * 281474976710656) 55 + 256)) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)).
      2:{ replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia). f_equal.
          rewrite !Z.shiftr_div_pow2 by lia. change (2^55) with (281474976710656 * 128). change (2^7) with 128.
          rewrite <- Z.div_div by lia. rewrite Z.div_mul by lia. lia. }
      apply evt_done. eexists. reflexivity. }
  intros ms' (y15 & ->). unfold Z_DIST_CODE.
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  assert (EDC : d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) by (unfold d_code; destruct (dd <? 256); reflexivity).
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci. clear Edci.

  (* not a5,a0; bltu a5,a4; add a0,a0,a4 *)
  zstep. zstep. brF.
  zstep.
  ck3. sl.
  match goal with MIx : mem_inv bosegs _ |- _ =>
    pose proof (u8ro_read bosegs _ Z_DIST_CODE (av8 dist_code_a 512) dci _ (wa (Z_DIST_CODE + dci)) (rod_dist_code _ MIx)
                  (av8_nth dist_code_a 512 dci ltac:(lia)) ltac:(lia) eq_refl) as RDdc end.
  unfold Z_DIST_CODE in RDdc.
  pose proof (dist_code_range dci Rdci) as Rdc30.
  remember (arr_get dist_code_a dci) as dc eqn:Edc. rewrite <- EDC in Edc.
  zs. clear RDdc. cbv beta. rewrite (bv8_small dc) by lia.
  zstep. zstep. brF.

  zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. rewrite (zb_lxor_ones (dl_As L + 2504)) by lia. zstep. brF.
  zstep. zstep.
  replace (wz (dl_As L + 2504 + dc * 4)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; lia).
  ck3. sl.
  pose proof (u16arr_read bosegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rdfc; lia).

  zstep. sl.
  zstep. ck3. zs. sl.
  zstep. zs. sl.
  zstep. zstep. zs. sl.
  (* 1.4: ld a6,200(sp) (s + 180, 1.3.1 t6); lw a5,0(a6); subw; add a0,-2; add a5,1; sw a5,0(a6); sw a0,0(s2) *)
  zstep. zs. zs. zstep. zstep. zs. zs.

  zstep. sl. zs. zstep. zs. zs.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  subst dc.
  replace (wz (ds_strstart S + ds_lookahead S + -3)) with (wz (ds_strstart S + ds_lookahead S - 3)) by (f_equal; lia).
  replace (wz (ds_strstart S + 1)) with (wz (ds_strstart (dist2_st (sdist2 S (d_code dd))) + 1)) by reflexivity.
  eapply HK.
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - unfold dist2_st, sdist2. constructor;
      [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exn_5; exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
  - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM].
Qed.

Lemma slowA_ins : forall (n : nat) (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (mi : Z) (v13 v14 : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.ILIG wsG hsG X -> ds_prev_length X = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart X + Z.of_nat n + 1 <= 2 * wsG -> 0 <= mi -> mi + 2 < 2 * wsG ->
  (forall (x5 x6 x7 x10 x11 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
     WI mb (deflate_slow_insert n X mi) m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
     evt bosegs Q (MS (insRA (deflate_slow_insert n X mi) mi v13 v14 x5 x6 x7 x10 x11 x16 x17) F (wz SL_INSX) fc None m (seg_rom bosegs))) ->
  KINSA Q mb X mi v13 v14.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction n as [|n IH]; intros Q mb X mi v13 v14 AM HI PLn N1 N258 SSn MI0 MI2 KEXIT; [lia|].
  unfold KINSA. intros until zresv. intros W.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.ILI_stepG wsG hsG X mi HI) as (HI' & ESS' & EPL').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & RHSg).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_INw as INw. pose proof E_INp as INp. pose proof E_INh as INh.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).

  set (Y := if ds_strstart X + 1 <=? mi then RefDeflSlow2.ins_str (set_strstart X (ds_strstart X + 1)) (ds_strstart X + 1) else set_strstart X (ds_strstart X + 1)).
  assert (EY : set_prev_length Y (ds_prev_length X - 1) = insl_st X mi) by reflexivity.
  assert (YPL : ds_prev_length Y = ds_prev_length X) by (subst Y; destruct (_ <=? _); reflexivity).
  assert (YSTRM : ds_strm Y = ds_strm X) by (subst Y; destruct (_ <=? _); reflexivity).

  assert (FIN : forall (x5 x6 x7 x10 x11 x16 x17 : word) (mm : mem) (zq1 zq2 zq3 : list byte) (zqv : word),
    WI mb Y mm (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zq1 zq2 zq3 zqv ->
    evt bosegs Q (MS (insRA X mi v13 v14 x5 x6 x7 x10 x11 x16 x17) F (wz 0x93688) fc None mm (seg_rom bosegs))).
  { intros until zqv. intros W'. pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL.
    unfold insRA, SL_INSX, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *. unfold slow_W in MU, AM.
    pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m0 _) => pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m0) as MUf end.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
    open_DSTAGs ST. open_A GA. rewrite YPL in GA.
    zstep. sl. zs. zs. zs. zs.
    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (W2 : WI mb (insl_st X mi) m1 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zq1 zq2 zq3 zqv) end.
    { rewrite <- EY. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
      - constructor; [exn_5; unfold dsA_cells; dsred; rewrite <- ?YPL; close_cells GA | exact GB| exact GC| exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      - dsred. rewrite ?YSTRM. rewrite ?YSTRM in ZS2. rewrite ?YSTRM in OUT2. rewrite ?YSTRM in ROOM. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
    zstep. if_cases KX; zify_cond KX.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (P.Z_slow_model.slow_insert_more n' X mi PLn) in KEXIT.
      pose proof (IH Q mb (insl_st X mi) mi v13 v14 AM HI' ltac:(rewrite EPL', PLn; lia) ltac:(lia) ltac:(lia) ltac:(rewrite ESS'; lia) MI0 MI2 KEXIT) as IHX.
      unfold KINSA, insRA, SL_INS, Z_slowA_hash.SH96, Z_slowA_hash.SHML in IHX. rewrite ESS' in IHX.
      replace (ds_strstart X + 1 + 1) with (ds_strstart X + 2) in IHX by lia. eapply IHX. exact W2.
    -
      assert (N0 : n = 0%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (P.Z_slow_model.slow_insert_last X mi PLn) in KEXIT.
      zstep. unfold insRA, SL_INSX, Z_slowA_hash.SH96, Z_slowA_hash.SHML in KEXIT. rewrite ESS' in KEXIT.
      replace (ds_strstart X + 1 + 1) with (ds_strstart X + 2) in KEXIT by lia. eapply KEXIT. exact W2. }

  winv_intro W. unfold insRA, SL_INS, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *. unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.

  zstep. sl. zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
  -
    tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
    eapply FIN. subst Y. replace (ds_strstart X + 1 <=? mi) with false by (symmetry; apply Z.leb_gt; lia).
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
  -
    tr_groupsAGs MUs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (P.Z_slow_kit.box _ (proj1 (fine_passiveA L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _ _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM))) as BZS1;
      pose proof (P.Z_slow_kit.box _ (proj2 (fine_passiveA L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _ _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM))) as BOUT1 end.
    clear MUs BZS BOUT.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) => pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * wsG); (dl_Ah L, dl_Ah L + 2 * hsG)] m1) as MUg end.
    open_winGs Gwin.

    (* 1.4                      ; lb; bnez; ld a0,256(sp) (NEW: s + 144, 1.3.1 ra); lw a1,0(a0); li a0,31; bltu *)
    zstep. zstep. sl. zstep. zs. zstep. zstep. brF.
    zstep. zstep. sl.
    zstep. zstep. sl.
    zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. zs. sl.

    zstep. zstep. zstep.
    ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (ds_strstart X + 3) ltac:(apply Rwb; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) => assert (Gwin' : dwinGs bosegs m1 L X wsG) by exact Gwin end. clear Gwin LW.
    sl. zstep. zstep. zs. sl.

    zstep. zstep. zstep.
    rewrite (P.Z_slow_model.hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) by lia.
    pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3)) ltac:(lia)) as Rhv.
    remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) as h eqn:Eh.
    pose proof (lag_sp _ _ _ _ _ LAY) as Qsp. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. pose proof (lag_ph _ _ _ _ _ LAY) as Qph. pose proof (lag_zp _ _ _ _ _ LAY) as Qzp. pose proof (lag_zh _ _ _ _ _ LAY) as Qzh.
    unfold apart, sh_apart in Qsp, Qsh, Qph, Qzp, Qzh.
    open_u16Gs Ghead. open_u16Gs Gprev. pose proof (lnag_head _ LENS) as Lhead. pose proof (lnag_prev _ LENS) as Lprev.
    zs.

    (* 1.4: add a1,s4,s0 (s4 = s + 120 >> 3; 1.3.1 reloaded it from 216(sp)); lbu; bnez *)
    zstep. zstep. sl.
    zstep. zs. zstep. zstep. rewrite (P.Z_slow_model.shl32_shr31 h) by lia. zstep.
    gF. zstep. zstep. zstep. gX. gF.
    zstep. al2 (dl_Ah L + 2 * h). gF.
    ck3. sl.
    (* 1.4: add a1,s6,s0 (s6 = s + 112 >> 3; 1.3.1 reloaded it from 208(sp)); lbu; bnez *)
    zstep. zstep. sl.
    ld16 Ghead (ds_head X) hsG (dl_Ah L) h ltac:(apply Rhb; lia).
    pose proof (Rhb h ltac:(lia)) as Rhh.

    zstep. zstep. zstep. zs. sl.
    zstep. zs. zstep.
    zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
    pose proof (LmatchModel.land_upper_both (ds_strstart X + 1) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land (ds_strstart X + 1) (ds_w_mask X)) as pi eqn:Epi.
    zstep.
    gF. zstep. zstep. zstep. gX. gF.
    zstep. al2 (dl_Ap L + 2 * pi). gF.
    ck3. sl.
    st16 Gprev (ds_prev X) wsG (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).

    gF. zstep. sl.
    st16 Ghead (ds_head X) hsG (dl_Ah L) h (wrap16 (ds_strstart X + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).

    tr_groupsAGs MUg.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (Gprev3 : dprevGs bosegs mm L (set_prev X (arr_set (ds_prev X) pi (arr_get (ds_head X) h))) wsG) by (unfold dprevGs, u16arr; dsred; exact Gprev);
      assert (Ghead3 : dheadGs bosegs mm L (set_head X (arr_set (ds_head X) h (wrap16 (ds_strstart X + 1)))) hsG) by (unfold dheadGs, u16arr; dsred; exact Ghead) end.
    fine_pass L inp rest0 lo sp SPH LAY BEL IO MUg BZS1 BOUT1 ROOM ZS2 OUT2.
    eapply FIN. subst Y. replace (ds_strstart X + 1 <=? mi) with true by (symmetry; apply Z.leb_le; lia).
    subst h pi. replace (ds_strstart X + 3) with (ds_strstart X + 1 + 2) in * by lia.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + unfold RefDeflSlow2.ins_str. cbv zeta. constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinGs; dsred; exact Gwin'| dsred; exact Gprev3| dsred; exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma slowA_dexit : forall (mb : mem) (Xf : deflate_state) (mi sn se : Z)
    (x5 x6 x7 x10 x11 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Xf m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  evt bosegs (fun ms => exists (m' : mem) (y10 y15 : word),
      WI mb (exit_st Xf) m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv
      /\ ms = MS (slowRA L sp gp tp x5 x6 x7 y10 (wz 2) (wz (ds_strstart Xf + 1)) (wz sn) (wz se) y15 x16 x17
                         (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3))
                         (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3))
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)))
                 F (wz (if sn =? se then SL_FBA else SL_HEAD)) fc None m' (seg_rom bosegs))
    (MS (insRA Xf mi (wz sn) (wz se) x5 x6 x7 x10 x11 x16 x17) F (wz SL_INSX) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rsn Rse. winv_intro W. unfold slowRA, insRA, SL_INSX, SL_HEAD, SL_FBA, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  ck3. sl. zs.
  zstep. zstep. zstep. sl. zstep. zs.
  zstep. sl. zs.
  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (exit_st Xf) mm (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - unfold exit_st. constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - replace (sn =? se) with false by (symmetry; apply Z.eqb_neq; lia).
    apply evt_done. exn_3. split; [exact W2| reflexivity].
  - replace (sn =? se) with true by (symmetry; apply Z.eqb_eq; lia).
    apply evt_done. exn_3. split; [exact W2|]. replace se with sn by lia. reflexivity.
Qed.
End D2.
Arguments KINSA : clear implicits.
