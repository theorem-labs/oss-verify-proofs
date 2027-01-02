(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_fbA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_fbA.v from live:BOBB/Z_slowA_fbA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 51662d48c32f609fda224d420a3d5797 *)
(* [comment removed for export] *)
(* B 1.4 (                    ,           s2; DEV over             's              and its DEV hash / kit2 / kit3):
   deflate_slow's FLUSH_BLOCK(s, 0) after a match re-walked on the 1.4 image: SL_FBA         .. the call of
   _tr_flush_block (ra SL_FBA_RA        ), .. the call of flush_pending (ra SL_FPA_RA        ), .. SL_AVJ's avail_out
   test (SL_HEAD / SL_EPI).  The entry state is the one dist's exit leaves (kit2 KSA 1.4: s3 / s4 / s6 / s7 = s + 144 /
   120 / 112 / 88 >> 3, s5 = SH96, s8 = shadow (s + 184), s10 = s + 128 >> 3, s11 = shadow (s + 172)); s3 then holds
   shadow (s + 152) and, after the first call, shadow (s); 1.4 reloads s from slot 176 into s4 and t3 (`mv t3,s4`) and
   reloads only t4 / t5 / t6 / ra after flush_pending.  The junk words are hash 1.4's ELM ones. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeLF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_lmatchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_lmatchA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_hash.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_kit3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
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

Lemma fbo_fp : forall X last, flush_block_only X last = flush_pending (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last).
Proof. intros X last. unfold flush_block_only, ubsan_halts.W5U.U.Z_slow_model.fbo2, ubsan_halts.W5U.U.Z_slow_model.fbo1,
  fb_buf, fb_len. reflexivity. Qed.

Lemma fbo2_facts : forall {wsG hsG lbG : Z} X last, flush_ok X last -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last) /\ ds_lit_bufsize (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last) * 4
    = 4 * lbG /\ 0 <= cs_avail_out (ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last)) < 2^31
  /\ ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last) = ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo1 X last) /\
    ds_strstart (ubsan_halts.W5U.U.Z_slow_model.fbo1 X last) = ds_strstart X
  /\ cs_out_rev (ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo1 X last)) = cs_out_rev (ds_strm X).
Proof.
  intros wsG hsG lbG X last FOK LBS RAO.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X last lbG FOK
    LBS) as (_ & _ & _ & _ & _ & _ & _ & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (ubsan_halts.W5U.U.Z_slow_model.tfb_keep X last) as (E1 & _ & EO & EAO).
  pose proof (PF_fields _ _ (PF_tfb X (fb_buf X) (fb_len X) last)) as (_ & _ & (_ & Elb & _) & _).
  assert (ELB2 : ds_lit_bufsize (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last) = lbG) by (unfold
    ubsan_halts.W5U.U.Z_slow_model.fbo2, ubsan_halts.W5U.U.Z_slow_model.fbo1; dsred; rewrite Elb; exact LBS).
  assert (ES2 : ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo2 X last) = ds_strm (ubsan_halts.W5U.U.Z_slow_model.fbo1 X
    last)) by (unfold ubsan_halts.W5U.U.Z_slow_model.fbo2; dsred; reflexivity).
  split; [|split; [lia| split; [rewrite ES2, EAO; exact RAO| split; [exact ES2| split; [exact E1| exact EO]]]]].
  unfold fp_ok. rewrite ELB2. rewrite ?(Z.mul_comm lbG 4). cbv zeta. fold (ubsan_halts.W5U.U.Z_slow_model.fbo3 X last).
  split; [exact BI9|]. split; [exact RP10|]. split; [exact PB10|]. split; [exact RPO10|]. split; [exact RPOL| exact RTO].
Qed.

Section FA.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma A_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma A_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Lemma fbA_w1 : forall (mb : mem) (X : deflate_state) (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  flush_ok X 0 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG ->
  evt bosegs (fun ms => exists (y14 : word),
      ms = MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_As L)) (wz (bufvA L X)) (wz (fb_len X)) (wz 0) y14 x15 x16 x17
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                   (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                   (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
              F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bosegs))
    (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17
               (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
               (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))) F (wz SL_FBA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W FOK LBS WSX. winv_intro W. unfold slowRA, SL_FBA, SL_FBA_RA, ZA_TR_FLUSH_BLOCK, Z_slowA_hash.SH96, Z_slowA_hash.SHML, wnot in *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX
    ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK
    LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  rewrite WSX in Rss, Rla.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs. pose proof A_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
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
    open_winGs Gwin.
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
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X1 m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X1 <= 65536 ->
  evt bosegs (fun ms => exists (m' : mem),
      ms = MS (mkR (wz SL_FPA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                   (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                   (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                   (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
              F (wz ZA_FLUSH_PENDING) fc None m' (seg_rom bosegs)
      /\ WI mb (set_block_start X1 (ds_strstart X1)) m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FBA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
             (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz SL_FBA_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rss. winv_intro W. unfold SL_FBA_RA, SL_FPA_RA, ZA_FLUSH_PENDING, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  open_DSTAGs ST. open_A GA.

  (* 1.4                      ; bnez; lbu a0,0(s3); bnez; lwu a0,0(s1); ld s4,176(sp) (NEW: s); srl s3,s4,3;
     sd a0,152(s4); add s3,s3,s0; lbu; bnez; ld a0,0(s4); jal flush_pending *)
  zstep. sl. zstep. sl. zs. zstep. zstep. zs. zstep. zstep. sl. zs.
  zstep.
  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma fbA_w3 : forall (mb : mem) (Xf : deflate_state) (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb Xf m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  0 <= cs_avail_out (ds_strm Xf) < 2^31 ->
  evt bosegs (fun ms => exists (y11 : word),
      (cs_avail_out (ds_strm Xf) = 0
       /\ ms = MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
                        (wz 0) y11 a2 a3 a4 a5 a6 a7
                        (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                        (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                        (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                   F (wz SL_EPI) fc None m (seg_rom bosegs))
      \/ (cs_avail_out (ds_strm Xf) <> 0
       /\ ms = MS (slowRA L sp gp tp t0 t1 t2 (wz (cs_avail_out (ds_strm Xf))) y11 a2 a3 a4 a5 a6 a7
                           (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                           (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)))
                   F (wz SL_HEAD) fc None m (seg_rom bosegs)))
    (MS (mkR (wz SL_FPA_RA) (wz (sp + -368)) gp tp t0 t1 t2 (wz SHB) (wz (dl_As L + 172))
             v a1 a2 a3 a4 a5 a6 a7
             (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz (dl_As L)) SH96 (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
             (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) t3 t4 t5 t6)
        F (wz SL_FPA_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rao. winv_intro W. unfold slowRA, SL_FPA_RA, SL_HEAD, SL_EPI, Z_slowA_hash.SH96, Z_slowA_hash.SHML in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof A_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA.

  (* 1.4                      ; bnez; ld a0,0(s4); ld t4 / t5 / t6 / ra (4 reloads); beqz; and; bnez; mv t3,s4 (NEW);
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
Context {ALLOC : allocator}.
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
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation SI := (SINVA RT Σ0 L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma slowA_fbA : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> ds_lit_bufsize X = lbG -> ds_w_size X = wsG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  ZA_TRFB_COST <= rt_credit RT Σc ->
  (forall Σ', cs_avail_out (ds_strm (flush_block_only X 0)) = 0 -> SKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' (k + ZA_TRFB_COST) 0 (flush_block_only X 0)) ->
  (forall Σ', cs_avail_out (ds_strm (flush_block_only X 0)) <> 0 -> SKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ' (k + ZA_TRFB_COST) SL_HEAD (flush_block_only X 0)) ->
  KSA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k X.
Proof using AF AL BEL FDO FLP GR INO IO LAY LO LOS MST ONO SPH TRFBLK. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X FOK FE LBS WSX RAO ROOMF CRED KRET KHEAD. unfold KSA. intros x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof LO as G_LO'. unfold ZA_SLOW_STACK, RT_STACK in G_LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW. pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  assert (EU : bv_unsigned (wz (sp_ + -368)) = sp_ + -368) by (apply unsigned_lit; lia).

  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG X 0 wsG FOK WSX
    ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG X 0 lbG FOK
    LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & _).
  destruct (@fbo2_facts wsG hsG lbG X 0 FOK LBS RAO) as (FP2 & LB2 & RAO2 & ES2 & E1 & EO).
  rewrite WSX in Rss, Rla.
  set (X1 := ubsan_halts.W5U.U.Z_slow_model.fbo1 X 0) in *. set (X2 := ubsan_halts.W5U.U.Z_slow_model.fbo2 X 0) in *.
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
    rewrite EU in RA, PRESc. unfold SL_FBA_RA in Hc2'. rewrite (ret_pc_even 0x93908) in Hc2' by lia.
    change (tr_flush_block X (fb_buf X) (fb_len X) 0) with X1 in DREP1.
    destruct DREP1 as [(zq1 & zq2 & zq3 & zqv & ZS1) ST1].
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold apart, sh_apart in SEPos, SEPob, SEPoS, SEPzo.
    pose proof (SINVA_call (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      me LOS SPH LAY BEL IO INO ONO Σc Σ' k ZA_TRFB_COST X X1 m m1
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

    pose proof (fbA_w2 (ALLOC := ALLOC) RT AF Σ' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11 G_LO LOS SPH LAY BEL IO LV' LOW'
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
      rewrite EU in RA', PRES'. unfold SL_FPA_RA in Hc4'. rewrite (ret_pc_even 0x9393c) in Hc4' by lia.
      rewrite <- EXF in DREP3, DOUT3.
      destruct DREP3 as [(zr1 & zr2 & zr3 & zrv & ZS3) ST3].
      pose proof (SINVA_callo (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 me LOS SPH LAY BEL IO INO Σ' Σ'' (k + ZA_TRFB_COST) ZA_FP_COST X2 (flush_block_only X 0) m2 m3
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV2 RA' SAME'' PRES'
                    ltac:(intros x Hx; unfold slow_W in Hx; unfold fp_W; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _);
                          refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))); clear - GRw GRh GRl GRwa GRha GRla H1; lia)
                    ltac:(intros x Hx; unfold fp_W; cbn [outside]; clear - GRw GRh GRl GRwa GRha GRla Hx G_LO' Bs Bb BS NO0 SEPos SEPob SEPoS BEL; unfold dlay_belowAG in *; repeat split; lia)
                    ST3 ZS3 DOUT3 ROOMF) as SINV3.
      replace (k + ZA_TRFB_COST + ZA_FP_COST) with (k + ZA_TRFB_COST) in SINV3 by (unfold ZA_FP_COST; lia).
      pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV3) as AM3.
      pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV3) as W3.
      pose proof SAME'' as (EL'' & EF'' & _ & _).
      assert (LV'' : forall cc, In cc (dchunksAG L wsG hsG lbG) -> In cc (rt_live RT Σ'')) by (intros cc Hcc; rewrite EL'', EL'; exact (LV cc Hcc)).
      assert (LOW'' : rt_sp0 RT Σ'' - STACK_WIN <= lo) by exact (deg_low _ _ _ _ _ _ _ _ _ (proj1 (proj2 SINV3))).
      assert (RAOF : 0 <= cs_avail_out (ds_strm (flush_block_only X 0)) < 2^31).
      { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_avail_outG X 0
        FOK RAO). lia. }

      pose proof (fbA_w3 RT AF Σ'' L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV'' LOW''
                    m3 (flush_block_only X 0) u0 u1 u2 v' b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc2 m3 zr1 zr2 zr3 zrv AM3 W3 RAOF) as W.
      walk_cps W c4 Hc4' Σ'' MST. intros c5 Hc5. clear Hc4'.
      destruct (ASTA_unpack RT Σ'' _ _ c5 Hc5) as (ms5 & (y11 & [[A0 ->]|[A0 ->]]) & Hc5'); clear Hc5.
      * eapply (KRET Σ'' A0); [exact SINV3| exact Hc5'].
      * eapply (KHEAD Σ'' A0); [exact SINV3| exact Hc5'].
Qed.
End FAG.
