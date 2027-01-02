(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_slowA_tail.v md5                                  *)
(* w5a-carry (            ): A/Zg_slowA_tail.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2d3fa4be3101b26ac291a1070edac72f *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.LmatchModel ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_lmatchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_lmatchA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_hash.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_tail1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_slowA_kitD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Section TLG.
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
Lemma V_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma V_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma V_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition tailRG (x1 x8 x10 x11 x12 x13 x14 x18 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -368)) gp tp (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (dl_As L + 168)) x8 (wz (dl_As L + 172))
      x10 x11 x12 x13 x14 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) x18 x19
      (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB)
      (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 140) 3))
      x28 x29 x30 x31.

Definition tailpostG (mb : mem) (Y : deflate_state) (snY : Z) (F : bvmap 5 word) (fc : fcsr0) (x28 x29 x30 x31 : word)
    (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem),
      WI mb Y m' j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv /\
      ( (flush = 4 /\ exists y14 : word,
         ms = MS (tailRG (wz (if 0 <=? ds_block_start Y then SL_FBC_RA1 else SL_FBC_RA2)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                         (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) y14 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152)) x28 x29 x30 x31)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom asegs))
     \/ (flush <> 4 /\ snY = 0 /\ exists y8 y11 y12 y13 y14 : word,
         ms = MS (tailRG (wz SL_FILL_RA) y8 (wz 1) y11 y12 y13 y14 (wz (dl_As L + 180)) (wz (dl_As L + 152)) x28 x29 x30 x31) F (wz SL_EPI) fc None m' (seg_rom asegs))
     \/ (flush <> 4 /\ snY <> 0 /\ exists y14 : word,
         ms = MS (tailRG (wz (if 0 <=? ds_block_start Y then SL_FBD_RA1 else SL_FBD_RA2)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                         (wz (dl_As L)) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 0) y14 (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 152)) x28 x29 x30 x31)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom asegs))).

Lemma slowA_tailg : forall (mb : mem) (X1 : deflate_state)
    (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  strip_inv X1 -> 0 <= flush <= 5 -> (ds_match_available X1 <> 0 -> 1 <= ds_strstart X1) -> ds_strstart X1 <= 65536 ->
  ds_w_size X1 = wsG -> ds_lit_bufsize X1 = lbG ->
  let sB := if negb (ds_match_available X1 =? 0) then break1_st X1 else X1 in
  0 <= ds_sym_next sB < 2^31 ->
  (flush = 4 -> flush_ok (tail_st sB) 1) ->
  (flush <> 4 -> ds_sym_next sB <> 0 -> flush_ok (tail_st sB) 0) ->
  evt asegs (tailpostG mb (tail_st sB) (ds_sym_next sB) F fc x28 x29 x30 x31 j16 j24 j32 zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FILL_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz 0)
             x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 180)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
             (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184))
             (wz (Z.shiftr (dl_As L + 140) 3)) x28 x29 x30 x31) F (wz SL_TAIL) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W SV HFL SS1 SS2 WS LBS sB RSN FOKC FOKD. winv_intro W. unfold tailpostG, tailRG, SL_TAIL, SL_FILL_RA, SH96 in *.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof V_INs as INs. pose proof V_INw as INw. pose proof V_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.

  assert (C324 : forall (y10 y11 y12 y13 y14 : word) (mm : mem),
    WI mb sB mm j16 j24 j32 (wz (Z.shiftr (dl_As L + 96) 3)) zp1 zp2 zp3 zresv ->
    evt asegs (tailpostG mb (tail_st sB) (ds_sym_next sB) F fc x28 x29 x30 x31 j16 j24 j32 zp1 zp2 zp3 zresv)
    (MS (mkR (wz SL_FILL_RA) (wz (sp + -368)) gp tp (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz (dl_As L + 172))
             y10 y11 y12 y13 y14 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 180)) (wz (dl_As L + 152))
             (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 140) 3))
             x28 x29 x30 x31) F (wz 0x943e0) fc None mm (seg_rom asegs))).
  { intros y10 y11 y12 y13 y14 mm W'. clear MU WM MI STK ZSH FRL ST ZS OUT ROOM.
    pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL. unfold slow_W in MU.
    unfold tailpostG, tailRG, SL_FILL_RA, ZA_TR_FLUSH_BLOCK, SL_FBC_RA1, SL_FBC_RA2, SL_FBD_RA1, SL_FBD_RA2, SL_EPI, SH96.
    assert (SVs : 0 <= ds_strstart sB <= 65536) by (subst sB; destruct (negb _); [unfold break1_st, slit1; dsred|]; lia).
    assert (WS2 : ds_w_size (tail_st sB) = wsG) by (subst sB; destruct (negb _); [unfold break1_st, slit1, tail_st; dsred|unfold tail_st; dsred]; exact WS).
    assert (LBS2 : ds_lit_bufsize (tail_st sB) = lbG) by (subst sB; destruct (negb _); [unfold break1_st, slit1, tail_st; dsred|unfold tail_st; dsred]; exact LBS).
    assert (EST2 : ds_strstart (tail_st sB) = ds_strstart sB) by reflexivity.
    assert (EBS2 : ds_block_start (tail_st sB) = ds_block_start sB) by reflexivity.
    pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
    pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mm) as MUs.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
    open_DSTAGs ST. open_A GA. open_D GD.
    zstep. zstep. zstep. if_false. zs. zstep. zstep.
    eapply (evt_cut asegs (fun ms' => ms' = MS (mkR (wz 0x930a8) (* 1.4 (       ): SL_FILL_RA; was the decimal 1.3.1 RA 601308 =         *)(wz (sp + -368)) gp tp (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172))
             (wz 2) (wz (if ds_strstart sB <? 2 then ds_strstart sB else 2)) (wz (ds_strstart sB)) y13 y14 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 180)) (wz (dl_As L + 152))
             (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 140) 3))
             x28 x29 x30 x31) F (wz 0x94400) fc None mm (seg_rom asegs))).
    { zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
      - apply evt_done. replace (ds_strstart sB <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
      - zstep. apply evt_done. replace (ds_strstart sB <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
    intros ms' ->.
    assert (Rins : 0 <= (if ds_strstart sB <? 2 then ds_strstart sB else 2) <= 2) by (destruct (Z.ltb_spec (ds_strstart sB) 2); lia).
    zstep. ck3. zstep. if_false. zstep. zs. zstep.

    tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (W2 : WI mb (tail_st sB) m1 j16 j24 j32 (wz (Z.shiftr (dl_As L + 96) 3)) zp1 zp2 zp3 zresv) end.
    { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
      - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }

    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    -
      ck3. zstep. if_false. zs.
      zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      +
        zstep. apply evt_done. eexists. split; [exact W2|]. right. left. split; [lia|]. split; [cbn [ds_sym_next tail_st set_insert] in KS |- *; lia|]. do 5 eexists. reflexivity.
      +
        specialize (FOKD ltac:(lia) ltac:(lia)).
        destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG (tail_st
          sB) 0 wsG FOKD WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
        destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG (tail_st
          sB) 0 lbG FOKD LBS2) as (FBS & BI & Rdiff & Rbs & _).
        rewrite EST2, EBS2 in *. assert (RBS : - 2^63 <= ds_block_start sB < 2^63) by lia.
        ck3. zstep. if_false. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
        *
          zstep. zstep. zstep. zstep. zstep.
          apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. eexists.
          replace (0 <=? ds_block_start sB) with false by (symmetry; apply Z.leb_gt; lia).
          unfold bufvA. rewrite (EBN ltac:(lia)), ELEN.
          replace (wz (ds_strstart sB + - (ds_block_start sB mod 18446744073709551616))) with (wz (ds_strstart sB - ds_block_start sB))
            by (apply Z_to_bv_eqm; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia).
          reflexivity.
        * zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. eexists.
          replace (0 <=? ds_block_start sB) with true by (symmetry; apply Z.leb_le; lia).
          unfold bufvA. rewrite (EBP ltac:(lia)), ELEN.
          replace (Z.land (ds_block_start sB) 4294967295) with (ds_block_start sB) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
          replace (ds_strstart sB + - ds_block_start sB) with (ds_strstart sB - ds_block_start sB) by lia.
          reflexivity.
    -
      specialize (FOKC ltac:(lia)).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.fbo_buf_okG (tail_st sB)
        1 wsG FOKC WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.flush_ok_fboG (tail_st
        sB) 1 lbG FOKC LBS2) as (FBS & BI & Rdiff & Rbs & _).
      rewrite EST2, EBS2 in *. assert (RBS : - 2^63 <= ds_block_start sB < 2^63) by lia.
      ck3. zstep. if_false. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      +
        zstep. zstep. zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. eexists.
        replace (0 <=? ds_block_start sB) with false by (symmetry; apply Z.leb_gt; lia).
        unfold bufvA. rewrite (EBN ltac:(lia)), ELEN.
        replace (wz (ds_strstart sB + - (ds_block_start sB mod 18446744073709551616))) with (wz (ds_strstart sB - ds_block_start sB))
          by (apply Z_to_bv_eqm; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia).
        reflexivity.
      + zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. eexists.
        replace (0 <=? ds_block_start sB) with true by (symmetry; apply Z.leb_le; lia).
        unfold bufvA. rewrite (EBP ltac:(lia)), ELEN.
        replace (Z.land (ds_block_start sB) 4294967295) with (ds_block_start sB) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        replace (ds_strstart sB + - ds_block_start sB) with (ds_strstart sB - ds_block_start sB) by lia.
        reflexivity. }

  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  open_DSTAGs ST. open_A GA.
  zstep. ck3. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep.
  zstep. if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by lia.
  -
    assert (EsB : sB = X1) by (subst sB; replace (ds_match_available X1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    clearbody sB. subst sB.
    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    eapply C324. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [do 5 eexists; exact GA | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS | exact LAY0| assumption| assumption].
    + split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
  -
    assert (EsB : sB = break1_st X1) by (subst sB; replace (ds_match_available X1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    clearbody sB. subst sB. specialize (SS1 KM).
    open_D GD. open_winGs Gwin. open_pendGs Gpend. open_ct Glt.
    pose proof (lnag_pend _ LENS) as Lpend. pose proof (lnag_ltf _ LENS) as Lltf.
    zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zs. zstep. if_false.
    zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
    ck3. zstep. if_false.
    ck3. zstep. if_false.
    ld8 Gwin (ds_window X1) (2 * wsG) (dl_Aw L) (ds_strstart X1 + -1) ltac:(apply Rwb; lia).
    pose proof (Rwb (ds_strstart X1 + -1) ltac:(lia)) as Rc.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Gwin' : dwinGs asegs mm L X1 wsG) by exact Gwin end. clear Gwin LW.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_sb _ _ _ _ _ LAY) as Qsb. pose proof (lag_zb _ _ _ _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.
    ck3. zs. zstep. if_false.
    zs. zstep. zstep. zs. ck3. zstep. if_false.
    pb_store Gpend (ds_pending_buf X1) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1) (wrap8 0) ltac:(reflexivity).
    zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
    pb_store Gpend (arr_set (ds_pending_buf X1) (lbG + ds_sym_next X1) (wrap8 0)) (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1 + 1) (wrap8 0) ltac:(reflexivity).
    zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
    remember (arr_get (ds_window X1) (ds_strstart X1 + -1)) as c eqn:Ec.
    assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
    pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (lbG + ds_sym_next X1) (wrap8 0)) (lbG + ds_sym_next X1 + 1) (wrap8 0))
      (4 * lbG) (dl_Ab L) (lbG + ds_sym_next X1 + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).
    zstep. zstep. zstep.
    replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    ck3. zstep. if_false.
    pose proof (u16arr_read asegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X1) (ds_dyn_ltree_dl X1) 573) (2 * wrap8 c)
                  (wz (arr_get (ds_dyn_ltree_fc X1) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                  (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zs. clear RD. zstep.
    ct_store_fc Glt (ds_dyn_ltree_fc X1) (ds_dyn_ltree_dl X1) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X1) (wrap8 c) + 1))
      ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
    zstep. zstep. if_false. zs.

    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    eapply C324. subst c. unfold break1_st, slit1. cbv zeta. replace (ds_strstart X1 - 1) with (ds_strstart X1 + -1) by lia. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin'| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.
End TLG.
Arguments tailpostG : clear implicits. Arguments tailpostG {ALLOC}.

Section STGG.
Context {ALLOC : allocator}.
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
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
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
  pose proof (SINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINV_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_SLOW_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (slowA_tailg RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
                m X1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F fc m j16 j24 j32 zp1 zp2 zp3 zresv AM W0 SV HFL SS1 SS2 WS LBS RSN FOKC FOKD) as W.
  cbv zeta in W. fold sB in W.
  to_cps RT AF W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & CASES) & Hc1'). clear Hc1.
  pose proof (SINVA_of_WINV RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
  unfold tailRG in Hc1'.
  destruct CASES as [(HF & y14 & E)|[(NF & S0 & y8 & y11 & y12 & y13 & y14 & E)|(NF & S1 & y14 & E)]]; rewrite E in Hc1'; clear E.
  - exact (KC HF _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
  - specialize (KR NF S0). unfold SKAret in KR. exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ _ c1 SINV1 Hc1').
  - exact (KD NF S1 _ _ _ _ _ F fc m1 _ _ _ _ _ _ _ c1 SINV1 Hc1').
Qed.
End STGG.
