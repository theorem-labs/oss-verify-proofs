(* W5BD clone (                         ,                       ): W5BR/G/Zg_slowA_tail.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_slowA_tail.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_slowA_tail.v from live:BOBB/Zg_slowA_tail.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 5edbc5d18a0b36686c4b3581b1500bd0 *)
(* [comment removed for export] *)
(* B 1.4 (                    ,           s1; DEV over             's              +             and its DEV kit2 / kitD):
   deflate_slow's tail for any flush re-walked on the 1.4 image, SL_TAIL         .. CFD0         .. the flush test
          : Z_FINISH -> the call of _tr_flush_block at         (kit2 KSC 1.4); otherwise SL_SYMQ        : sym_next = 0
   -> SL_EPI with 1 (       ), else the call at         (kitD KSD 1.4).  Registers as in Z_slowA_tail1's 1.4 tailRA
   (t0 / t1 / t2 / t3 = s / s + 96 / s + 5900 / s + 5888, s0 = SHB, s2 = shadow (s + 172) from CFD0 on, s3 = shadow
   (s + 152) at the calls; s11 / t4 / t5 free); junk words KTL's (j144 j152 j160 j192, s + 140 >> 3). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_lmatchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_lmatchA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_fillw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_lm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_kitD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_tail1.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)


(* w5b-carry P4: the RT text's asegs notation dropped *)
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

Section TLG.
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
Lemma V_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma V_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma V_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition tailRG (x1 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x29 x30 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -368)) gp tp (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz SHB) (wz (dl_As L + 172))
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 96) 3))
      (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (dl_As L + 128))
      (wz (Z.shiftr (dl_As L + 172) 3)) x27 (wz (dl_As L + 5888)) x29 x30 (wz (dl_As L + 168)).

Definition tailpostG (mb : mem) (Y : deflate_state) (snY : Z) (F : bvmap 5 word) (fc : fcsr0) (x27 x29 x30 : word)
    (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem),
      WI mb Y m' j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv /\
      ( (flush = 4 /\ exists y14 y15 y16 y17 : word,
         ms = MS (tailRG (wz SL_FBC_RA) (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) y14 y15 y16 y17
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x27 x29 x30)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom bosegs))
     \/ (flush <> 4 /\ snY = 0 /\ exists y11 y12 y13 y14 y15 y16 y17 y18 y19 : word,
         ms = MS (tailRG (wz SL_FILL_RA) (wz 1) y11 y12 y13 y14 y15 y16 y17 y18 y19 x27 x29 x30)
                 F (wz SL_EPI) fc None m' (seg_rom bosegs))
     \/ (flush <> 4 /\ snY <> 0 /\ exists y14 y15 y16 y17 : word,
         ms = MS (tailRG (wz SL_FBD_RA) (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 0) y14 y15 y16 y17
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) x27 x29 x30)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom bosegs))).

Lemma slowA_tailg : forall (mb : mem) (X1 : deflate_state)
    (x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  strip_inv X1 -> 0 <= flush <= 5 -> (ds_match_available X1 <> 0 -> 1 <= ds_strstart X1) -> ds_strstart X1 <= 65536 ->
  ds_w_size X1 = wsG -> ds_lit_bufsize X1 = lbG ->
  let sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1 in
  0 <= ds_sym_next sB < 2^31 ->
  (flush = 4 -> flush_ok (tail_st sB) 1) ->
  (flush <> 4 -> ds_sym_next sB <> 0 -> flush_ok (tail_st sB) 0) ->
  evt bosegs (tailpostG mb (tail_st sB) (ds_sym_next sB) F fc x27 x29 x30 j144 j152 j160 j192 zp1 zp2 zp3 zresv)
    (MS (fillRA L sp gp tp x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (dl_As L + 168)))
        F (wz SL_TAIL) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV HFL SS1 SS2 WS LBS sB RSN FOKC FOKD. winv_intro W. unfold tailpostG, tailRG, fillRA, SL_TAIL, SL_FILL_RA, wnot in *.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof V_INs as INs. pose proof V_INw as INw. pose proof V_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.

  assert (CFD0 : forall (y10 y12 y13 y14 y15 y16 y17 : word) (mm : mem),
    WI mb sB mm j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
    evt bosegs (tailpostG mb (tail_st sB) (ds_sym_next sB) F fc x27 x29 x30 j144 j152 j160 j192 zp1 zp2 zp3 zresv)
    (MS (tailRG (wz SL_FILL_RA) y10 (wz (Z.shiftr (dl_As L + 168) 3 + SHB)) y12 y13 y14 y15 y16 y17 (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) x27 x29 x30)
        F (wz 0x93f60) fc None mm (seg_rom bosegs))).
  { intros y10 y12 y13 y14 y15 y16 y17 mm W'. clear MU WM MI STK ZSH FRL ST ZS OUT ROOM.
    pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL. unfold slow_W in MU.
    unfold tailpostG, tailRG, SL_FILL_RA, ZA_TR_FLUSH_BLOCK, SL_FBC_RA, SL_FBD_RA, SL_EPI.
    assert (SVs : 0 <= ds_strstart sB <= 65536) by (subst sB; destruct (negb _); [unfold break1_st, slit1; dsred|]; lia).
    assert (WS2 : ds_w_size (tail_st sB) = wsG) by (subst sB; destruct (negb _); [unfold break1_st, slit1, tail_st; dsred|unfold tail_st; dsred]; exact WS).
    assert (LBS2 : ds_lit_bufsize (tail_st sB) = lbG) by (subst sB; destruct (negb _); [unfold break1_st, slit1, tail_st; dsred|unfold tail_st; dsred]; exact LBS).
    assert (EST2 : ds_strstart (tail_st sB) = ds_strstart sB) by reflexivity.
    assert (EBS2 : ds_block_start (tail_st sB) = ds_block_start sB) by reflexivity.
    assert (ESN2 : ds_sym_next (tail_st sB) = ds_sym_next sB) by reflexivity.
    pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
    pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mm) as MUs.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
    open_DSTAGs ST. open_A GA. open_D GD.

    zstep. zstep. sl. zs. zstep. zstep. zstep.
    (* 1.4                       ; lb; bnez; lwu a3,172(t0); li a2,2; add a0,t3,44; mv a1,a3;                    *)
    eapply (evt_cut bosegs (fun ms' => ms' = MS (tailRG (wz 601044) (wz (dl_As L + 5932)) (wz (if ds_strstart sB <? 2 then ds_strstart sB else 2)) (wz 2) (wz (ds_strstart sB)) y14 y15 y16 y17 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 144) 3)) x27 x29 x30)
                                           F (wz 0x93f84) fc None mm (seg_rom bosegs))); unfold tailRG.
    { zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
      - apply evt_done. replace (ds_strstart sB <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
      - zstep. apply evt_done. replace (ds_strstart sB <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    intros ms' ->.
    assert (Rins : 0 <= (if ds_strstart sB <? 2 then ds_strstart sB else 2) <= 2) by (destruct (Z.ltb_spec (ds_strstart sB) 2); lia).
    ck3. sl. zstep. zs.

    tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (W2 : WI mb (tail_st sB) m1 j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv) end.
    { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
      - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [exn_5; exact GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }

    zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    -
      ck3. sl. zs. zstep.
      zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      +
        zstep. apply evt_done. eexists. split; [exact W2|]. right. left. split; [lia|]. split; [lia|]. exn_9. reflexivity.
      +
        specialize (FOKD ltac:(lia) ltac:(lia)).
        destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG (tail_st sB) 0 wsG FOKD WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
        destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG (tail_st sB) 0 lbG FOKD LBS2) as (FBS & BI & Rdiff & Rbs & _).
        rewrite EST2, EBS2 in *.
        assert (RBS : - 2^63 <= ds_block_start sB < 2^63) by lia.
        ck3. sl. zs.
        zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia).
        *
          assert (NEG : ds_block_start sB < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
          zstep. zstep. zstep. zstep.
          first [rewrite (sub_guardB (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard (ds_strstart sB) (ds_block_start sB)) by lia]. gF.
          zstep. zstep. zstep.
          apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. exn_4.
          unfold bufvA. rewrite (EBN NEG), ELEN.
          replace (wz (ds_strstart sB + - Z.land (ds_block_start sB) 18446744073709551615)) with (wz (ds_strstart sB - ds_block_start sB))
            by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia).
          reflexivity.
        *
          assert (POS : 0 <= ds_block_start sB) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
          open_winGs Gwin.
          zstep. zstep. sl. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
          replace (Z.land (ds_block_start sB) 4294967295) with (ds_block_start sB)
            by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
          zstep. gF. zstep. zstep. zstep. gX.
          zstep. zstep. zstep.
          first [rewrite (sub_guardB_pos (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guardB (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard_pos (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard (ds_strstart sB) (ds_block_start sB)) by lia]. gT.
          zstep. zstep. zstep.
          apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. exn_4.
          unfold bufvA. rewrite (EBP POS), ELEN.
          reflexivity.
    -
      specialize (FOKC ltac:(lia)).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG (tail_st sB) 1 wsG FOKC WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG (tail_st sB) 1 lbG FOKC LBS2) as (FBS & BI & Rdiff & Rbs & _).
      rewrite EST2, EBS2 in *.
      assert (RBS : - 2^63 <= ds_block_start sB < 2^63) by lia.
      zstep. ck3. sl. zs.
      zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia).
      +
        assert (NEG : ds_block_start sB < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
        zstep. zstep. zstep. zstep.
        first [rewrite (sub_guardB (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard (ds_strstart sB) (ds_block_start sB)) by lia]. gF.
        zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. exn_4.
        unfold bufvA. rewrite (EBN NEG), ELEN.
        replace (wz (ds_strstart sB + - Z.land (ds_block_start sB) 18446744073709551615)) with (wz (ds_strstart sB - ds_block_start sB))
          by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia).
        reflexivity.
      +
        assert (POS : 0 <= ds_block_start sB) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
        open_winGs Gwin.
        zstep. zstep. sl. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
        replace (Z.land (ds_block_start sB) 4294967295) with (ds_block_start sB)
          by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        zstep. gF. zstep. zstep. zstep. gX.
        zstep. zstep. zstep.
        first [rewrite (sub_guardB_pos (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guardB (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard_pos (ds_strstart sB) (ds_block_start sB)) by lia | rewrite (sub_guard (ds_strstart sB) (ds_block_start sB)) by lia]. gT.
        zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. exn_4.
        unfold bufvA. rewrite (EBP POS), ELEN.
        reflexivity. }

  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. open_A GA.
  (* 1.4                                                        / t1 / t2 / t3 (4 reloads, NEW t2 / t3); bnez; lw a0,0(t6) *)
  ck3. zstep. zstep. zstep. zstep. sl. zs.
  zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
  -
    assert (EsB : sB = X1) by (subst sB; replace (ds_match_available X1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    clearbody sB. subst sB.
    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    eapply CFD0. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [exn_5; exact GA | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS | exact LAY0| assumption| assumption].
    + split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
  -
    assert (EsB : sB = break1_st X1) by (subst sB; replace (ds_match_available X1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    clearbody sB. subst sB. specialize (SS1 KM).
    open_D GD. open_winGs Gwin. open_pendGs Gpend. open_ct Glt.
    pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.

    zstep. zstep. sl.
    zstep. zstep. zs. sl.
    zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
    try replace (Z.land (ds_strstart X1 + -1) 4294967295) with (ds_strstart X1 + -1) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
    zstep.
    gF. zstep. zstep. zstep. gX. gF.
    ck3. sl.

    ck3. sl.
    ld8 Gwin (ds_window X1) (2 * wsG) (dl_Aw L) (ds_strstart X1 + -1) ltac:(apply Rwb; lia).
    pose proof (Rwb (ds_strstart X1 + -1) ltac:(lia)) as Rc.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Gwin' : dwinGs bosegs mm L X1 wsG) by exact Gwin end. clear Gwin LW.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

    ck3. zs. sl. zs. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF. ck3. sl.
    pb_store Gpend (ds_pending_buf X1) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1) (wrap8 0) ltac:(reflexivity).
    zstep. sl. zstep. zs. sl. zs. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF. ck3. sl.
    pb_store Gpend (arr_set (ds_pending_buf X1) (lbG + ds_sym_next X1) (wrap8 0)) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1 + 1) (wrap8 0) ltac:(reflexivity).
    zstep. sl. zstep. zs. sl. zs. zstep. zstep. zs.
    gF. zstep. zstep. zstep. gX. gF. ck3. sl.
    remember (arr_get (ds_window X1) (ds_strstart X1 + -1)) as c eqn:Ec.
    assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
    zstep. rewrite (Z.shiftl_mul_pow2 c 2) by lia. change (2 ^ 2) with 4.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (lbG + ds_sym_next X1) (wrap8 0)) (lbG + ds_sym_next X1 + 1) (wrap8 0))
      (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1 + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).

    zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. zstep. brF.
    zstep. zstep.
    replace (wz (dl_As L + 212 + c * 4)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; lia).
    ck3. sl.
    pose proof (u16arr_read bosegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X1) (ds_dyn_ltree_dl X1) 573) (2 * wrap8 c)
                  (wz (arr_get (ds_dyn_ltree_fc X1) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                  (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zs. clear RD. zstep.
    ct_store_fc Glt (ds_dyn_ltree_fc X1) (ds_dyn_ltree_dl X1) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X1) (wrap8 c) + 1))
      ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).

    zstep. sl. zs.

    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    eapply CFD0. subst c. unfold break1_st, slit1. cbv zeta. replace (ds_strstart X1 - 1) with (ds_strstart X1 + -1) by lia. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin'| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.
End TLG.
Arguments tailpostG : clear implicits.

Section STGG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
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

Lemma stage_tailg : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  strip_inv X1 -> 0 <= flush <= 5 -> (ds_match_available X1 <> 0 -> 1 <= ds_strstart X1) -> ds_strstart X1 <= 65536 ->
  ds_w_size X1 = wsG -> ds_lit_bufsize X1 = lbG ->
  let sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1 in
  0 <= ds_sym_next sB < 2^31 ->
  (flush = 4 -> flush_ok (tail_st sB) 1) ->
  (flush <> 4 -> ds_sym_next sB <> 0 -> flush_ok (tail_st sB) 0) ->
  (flush = 4 -> KSC RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k (tail_st sB)) ->
  (flush <> 4 -> ds_sym_next sB = 0 -> SKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k 1 (tail_st sB)) ->
  (flush <> 4 -> ds_sym_next sB <> 0 -> KSD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k (tail_st sB)) ->
  KTL RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 SV HFL SS1 SS2 WS LBS sB RSN FOKC FOKD KC KR KD.
  unfold KTL. intros until c. intros SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW.
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_tailg RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 F fc m j144 j152 j160 j192 zp1 zp2 zp3 zresv AM W0 SV HFL SS1 SS2 WS LBS RSN FOKC FOKD) as W.
  cbv zeta in W. fold sB in W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & CASES) & Hc1'). clear Hc1.
  pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  unfold tailRG in Hc1'.
  destruct CASES as [(HF & y14 & y15 & y16 & y17 & E)|[(NF & S0 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & E)|(NF & S1 & y14 & y15 & y16 & y17 & E)]];
    rewrite E in Hc1'; clear E.
  - eapply (KC HF); [exact SINV1| exact Hc1'].
  - specialize (KR NF S0). unfold SKAret in KR. eapply KR; [exact SINV1| exact Hc1'].
  - eapply (KD NF S1); [exact SINV1| exact Hc1'].
Qed.
End STGG.
