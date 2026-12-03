(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_fbB.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_fbB.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_fbB.v from live:BOBB/Z_slowA_fbB.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb f3ea3c8c76f85abc80e0abedbdfc93a7 *)
(* [comment removed for export] *)
(* B 1.4 (                    ,           s1; DEV over             's              and its DEV hash / kit2 / kit3):
   deflate_slow's FLUSH_BLOCK(s, 0) on the literal path re-walked on the 1.4 image: SL_FBB         .. the call of
   _tr_flush_block (ra SL_FBB_RA        ), .. the call of flush_pending (ra SL_FPB_RA        ), .. SL_LTAIL        .
   The entry state is kit2's KSB 1.4 (a1 = shadow (s + 96), s3 = shadow (s + 172), s4 = s >> 3, s5 = shadow (s + 164),
   s6 / s7 = s + 112 / 88 >> 3, s8 = shadow (s + 184), s10 = s + 96 >> 3, s11 = shadow (s + 176)); s5 then holds
   shadow (s + 152); the overflow guard of the window pointer is `bnez a2` (taken) at 1.4; after the first call 1.4
   reloads s into a0 from slot 176 (so a1 is a fresh word at flush_pending's entry); the exit is kit2's KLT 1.4.  The
   junk words are hash 1.4's ELM ones. *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateOverlay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeLF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeFB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_flushpendA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fbA.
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

Section FB.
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
Lemma B_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma B_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Lemma fbB_w1 : forall (mb : mem) (X : deflate_state) (x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  flush_ok X 0 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG ->
  evt bosegs (fun ms => exists (y12 y14 : word),
      ms = MS (mkR (wz SL_FBB_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (bufvA L X)) y12 (wz 0) y14 x15 x16 x17
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
                   (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
              F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bosegs)
      /\ y12 = wz (fb_len X))
    (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
             x10 (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x12 x13 x14 x15 x16 x17
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
        F (wz SL_FBB) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W FOK LBS WSX. winv_intro W. unfold SL_FBB, SL_FBB_RA, ZA_TR_FLUSH_BLOCK, Z_slowA_hash.SH96, Z_slowA_hash.SHML, wnot in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  rewrite WSX in Rss, Rla.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof B_INs as INs. pose proof B_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.

  assert (JOIN : forall (y11 y12 y13 y14 : word),
    y11 = wz (bufvA L X) ->
    (0 <= ds_block_start X -> ds_block_start X <= ds_strstart X) ->
    evt bosegs (fun ms => exists (y12' y14' : word),
      ms = MS (mkR (wz 604208) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (bufvA L X)) y12' (wz 0) y14' x15 x16 x17
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
                   (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
              F (wz 625104) fc None m (seg_rom bosegs)
      /\ y12' = wz (fb_len X))
    (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
             (wz (ds_block_start X)) y11 y12 y13 y14 x15 x16 x17
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
        F (wz 0x93810) fc None m (seg_rom bosegs))).
  { intros y11 y12 y13 y14 E11 BSS. subst y11.
    zs. zstep. zstep. zstep.
    first [rewrite (sub_guardB (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. gF.
    zstep. zstep. zstep. apply evt_done. exn_2. split; [reflexivity|].
    rewrite ELEN. apply Z_to_bv_eqm. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. }

  zstep. ck3. zstep. if_true. zs.
  zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia; try (change 18446744073709551615 with (Z.ones 64) in KS; rewrite Z.land_ones in KS by lia).
  -
    assert (NEG : ds_block_start X < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    zstep. zstep. sl.
    eapply evt_mono; [apply JOIN; [unfold bufvA; rewrite (EBN NEG); reflexivity| intros; lia]|].
    intros ms (y12' & y14' & -> & E12). exn_2. split; [reflexivity| exact E12].
  -
    assert (POS : 0 <= ds_block_start X) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
    open_winGs Gwin.
    zstep. zstep. if_true. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    try replace (Z.land (Z.land (ds_block_start X) 18446744073709551615) 4294967295) with (ds_block_start X)
      by (change 18446744073709551615 with (Z.ones 64); change 4294967295 with (Z.ones 32); rewrite !Z.land_ones by lia; rewrite !Z.mod_small by lia; reflexivity).
    zstep. zstep. brT. zstep. zstep. zstep. gXT.
    zstep. zstep. if_true.
    eapply evt_mono; [apply JOIN; [unfold bufvA; rewrite (EBP POS); reflexivity| intros; lia]|].
    intros ms (y12' & y14' & -> & E12). exn_2. split; [reflexivity| exact E12].
Qed.

Lemma fbB_w2 : forall (mb : mem) (X1 : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X1 m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X1 <= 65536 ->
  evt bosegs (fun ms => exists (m' : mem) (y11 : word),
      ms = MS (mkR (wz SL_FPB_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_S L)) y11 a2 a3 a4 a5 a6 a7
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bosegs)
      /\ WI mb (set_block_start X1 (ds_strstart X1)) m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FBB_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)) t3 t4 t5 t6)
        F (wz SL_FBB_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rss. winv_intro W. unfold SL_FBB_RA, SL_FPB_RA, ZA_FLUSH_PENDING, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof B_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  open_DSTAGs ST. open_A GA.

  (* 1.4                     ; bnez; lbu a0,0(s5); bnez; lwu a1,0(s1); ld a0,176(sp) (NEW: s); sd a1,152(a0);
     add a1,s4,s0; lbu; bnez; ld a0,0(a0); jal flush_pending *)
  zstep. sl. zstep. sl. zs. zstep. zs. zstep. zstep. sl. zs.
  zstep.
  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  apply evt_done. eexists. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma fbB_w3 : forall (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 x21 x22 x23 x24 x26 x27 t3 t4 t5 t6 x1 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 j216 : word),
  mem_inv bosegs m -> rw_cells bosegs m (sp + -368) (FRMA L flush ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j144 j152 j160 j192 j216) ->
  evt bosegs (eq (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                          v a1 a2 a3 a4 a5 a6 a7 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) x21 x22 x23 x24 (wz (dl_As L + 128)) x26 x27
                          (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                 F (wz SL_LTAIL) fc None m (seg_rom bosegs)))
    (MS (mkR x1 (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) x21 x22 x23 x24 (wz (dl_As L + 128)) x26 x27 t3 t4 t5 t6)
        F (wz SL_FPB_RA) fc None m (seg_rom bosegs)).
Proof using LO LOS SPH.
  intros until j216. intros MI FRL. unfold SL_FPB_RA, SL_LTAIL, FRMA, slowA_slots, slowA_saved in *. cbn [app] in FRL.
  assert (EU : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.
End FB.

Section FBG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation SI := (SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma slowA_fbB : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', KLT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' (k + ZA_TRFB_COST) (flush_block_only X 0)) ->
  KSB RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X FOK FE LBS WSX RAO ROOMF CRED KLT'. unfold KSB. intros x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof LO as G_LO'. unfold ZA_SLOW_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW. pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).

  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (@fbo2_facts wsG hsG lbG X 0 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  set (X1 := P.Z_slow_model.fbo1 X 0) in *. set (X2 := P.Z_slow_model.fbo2 X 0) in *.
  assert (EX2 : X2 = set_block_start X1 (ds_strstart X1)) by reflexivity.
  assert (EXF : flush_block_only X 0 = flush_pending X2) by apply fbo_fp.

  pose proof (fbB_w1 RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 F fc m zp1 zp2 zp3 zresv AM W0 FOK LBS WSX) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y12 & y14 & -> & ->) & Hc1'). clear Hc1.

  apply (TRFBLK Σc PMc (wz SL_FBB_RA) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
           (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 0) y14 x15 x16 x17
           (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
           (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168))
           F fc m L wsG hsG lbG X (fb_buf X) (fb_len X) 0 lo FDO MST eq_refl eq_refl).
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
  - exact Hc1'.
  - intros c2 (Σ' & Hc2 & SAME'). clear Hc1'.
    destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (v & m1 & RST & RA & PRESc & DREP1) & Hc2'). clear Hc2.
    destruct RST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F1 & fc1 & ->).
    rewrite EU in RA, PRESc. unfold SL_FBB_RA in Hc2'. rewrite (ret_pc_even 0x93830) in Hc2' by lia.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPos, SEPob, SEPoS, SEPzo.
    pose proof (SINVA_call RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST X X1 m m1
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV RA SAME' PRESc
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & _);
                        refine (conj _ (conj H2 (conj H3 (conj H7 I)))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS; repeat split; lia)
                  ltac:(intros x Hx; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx NO0 G_LO' SEPos SEPob SEPoS; repeat split; lia)
                  ST1 ZS1 EO) as SINV1.
    pose proof RA as (ART1 & MI1 & WM1 & STK1).
    pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1) as AM1.
    pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1) as W1.
    pose proof SAME' as (EL' & EF' & ESP' & ECR'). pose proof SAME as (EL & EF & _ & _).
    assert (LV' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ')) by (intros cc Hcc; rewrite EL'; exact (LV cc Hcc)).
    assert (LOW' : rt_sp0 RT Σ' - STACK_WIN <= lo) by exact (deg_low _ _ _ _ _ _ _ _ _ (proj1 (proj2 SINV1))).

    pose proof (fbB_w2 RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW'
                  m1 X1 t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F1 fc1 m1 zq1 zq2 zq3 zqv AM1 W1 ltac:(lia)) as W.
    walk_cps W c2 Hc2' Σ' MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ' _ _ c3 Hc3) as (ms3 & (m2 & y11 & -> & W2) & Hc3'). clear Hc3.
    rewrite <- EX2 in W2.
    pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV1 W2) as SINV2.
    pose proof SINV2 as (SAME2 & ENV2 & PRES2 & WMe2 & FR2 & ST2 & ZS2 & OUT2 & ROOM2 & DIN2).

    apply (FLP Σ' PMc (wz SL_FPB_RA) (wz (sp_ + -368)) gp (wz TP_A) t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             (wz (dl_S L)) y11 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L) 3)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)) t3 t4 t5 t6
             F1 fc1 m2 L wsG hsG lbG X2 rest0 (zlength inp) lo FDO MST eq_refl eq_refl).
    + split; [exn_4; exact ZS2| exact ST2].
    + exact OUT2.
    + rewrite EU. exact ENV2.
    + rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
    + unfold ZA_FP_COST. pose proof (deg_art _ _ _ _ _ _ _ _ _ ENV2) as ART2. lia.
    + rewrite EU. unfold dlay_belowAG in *. lia.
    + first [exact IO| eapply dio_sepAG_lower; [| exact IO]; first [rewrite EU; lia| lia]].
    + destruct ONO as [E0|IC]; [left; exact E0| right; rewrite EL', EL; exact IC].
    + exact FP2.
    + exact LB2.
    + exact RAO2.
    + rewrite <- EXF. exact ROOMF.
    + exact Hc3'.
    + intros c4 (Σ'' & Hc4 & SAME''). clear Hc3'.
      destruct (ASTA_unpack RT Σ'' _ _ c4 Hc4) as (ms4 & (v' & m3 & RST' & RA' & PRES' & DREP3 & DOUT3) & Hc4'). clear Hc4.
      destruct RST' as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & ->).
      rewrite EU in RA', PRES'. unfold SL_FPB_RA in Hc4'. rewrite (ret_pc_even 0x93860) in Hc4' by lia.
      rewrite <- EXF in DREP3, DOUT3.
      destruct DREP3 as [(zr1 & zr2 & zr3 & zrv & ZS3) ST3].
      pose proof (SINVA_callo RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO INO Σ' Σ'' (k + ZA_TRFB_COST) ZA_FP_COST X2 (flush_block_only X 0) m2 m3
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV2 RA' SAME'' PRES'
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fp_W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _);
                          refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                    ltac:(intros x Hx; unfold fp_W; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS NO0 SEPos SEPob SEPoS BEL; unfold dlay_belowAG in *; repeat split; lia)
                    ST3 ZS3 DOUT3 ROOMF) as SINV3.
      replace (k + ZA_TRFB_COST + ZA_FP_COST) with (k + ZA_TRFB_COST) in SINV3 by (unfold ZA_FP_COST; lia).
      pose proof SINV3 as (_ & ENV3 & _ & _ & FR3 & _).

      pose proof (fbB_w3 L flush lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH
                    u0 u1 u2 v' b1 b2 b3 b4 b5 b6 b7 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)) u3 u4 u5 u6 (wz 0x93860)
                    F2 fc2 m3 _ _ _ _ _ (deg_mi _ _ _ _ _ _ _ _ _ ENV3) FR3) as W.
      walk_cps W c4 Hc4' Σ'' MST. intros c5 Hc5. clear Hc4'.
      eapply (KLT' Σ''); [exact SINV3| exact Hc5].
Qed.
End FBG.
