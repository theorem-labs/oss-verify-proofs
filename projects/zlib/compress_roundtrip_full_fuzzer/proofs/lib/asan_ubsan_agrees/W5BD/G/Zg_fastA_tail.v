(* W5BD clone (                         ,                       ): W5BR/G/Zg_fastA_tail.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fastA_tail.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fastA_tail.v from live:BOBB/Zg_fastA_tail.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb ebfab41f7ff96500f1f7f8a02390a9f0 *)
(* [comment removed for export] *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateOverlay.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefFlushBlk13.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit2.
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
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

Section TLG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVF L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma V_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma V_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRF, FRMF, fastA_slots, slowA_saved, wnot in FRL; cbn [app] in FRL.

Definition tailpostG (mb : mem) (Y : deflate_state) (F : bvmap 5 word) (fc : fcsr0) (x1 x5 x6 x7 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 j32 : word)
    (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem),
      WI mb Y m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv /\
      ( (flush = 4 /\ exists (y14 : word),
         ms = MS (ftcR L sp gp tp FA_FBC_RA 1 Y x5 x6 x7 y14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom bosegs))
     \/ (flush <> 4 /\ ds_sym_next Y = 0 /\ exists (y11 y12 y13 : word),
         ms = MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz 1) y11 y12 y13 (wz (dl_As L + 5888)) x15 x16 x17
                      (wz (dl_As L + 88)) (wz SHB) x20 x21 (wz (dl_As L + 128)) x23 x24 (wz (dl_As L + 160)) (wz (dl_As L + 140)) x27 x28 x29 x30 x31)
                 F (wz FA_EPI) fc None m' (seg_rom bosegs))
     \/ (flush <> 4 /\ ds_sym_next Y <> 0 /\ exists (y14 : word),
         ms = MS (ftcR L sp gp tp FA_FBD_RA 0 Y x5 x6 x7 y14 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31)
                 F (wz ZA_TR_FLUSH_BLOCK) fc None m' (seg_rom bosegs))).

Lemma fastA_tailg : forall (mb : mem) (X1 : deflate_state)
    (x1 x5 x6 x7 x8 x10 x11 x12 x13 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
  0 <= flush <= 5 -> 0 <= ds_strstart X1 <= 65536 -> ds_w_size X1 = wsG -> ds_lit_bufsize X1 = lbG -> 0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> flush_ok (tail_st X1) 1) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> flush_ok (tail_st X1) 0) ->
  evt bosegs (tailpostG mb (tail_st X1) F fc x1 x5 x6 x7 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 j32 zp1 zp2 zp3 zresv)
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 172)) x10 x11 x12 x13 (wz (dl_As L + 5888)) x15 x16 x17 (wz (dl_As L + 88)) (wz SHB)
             x20 x21 (wz (dl_As L + 128)) x23 x24 (wz (dl_As L + 160)) (wz (dl_As L + 140)) x27 x28 x29 x30 x31)
        F (wz FA_TAIL) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W HFL SS WS LBS RSN FOKC FOKD. winv_intro W.
  unfold tailpostG, ftcR, FA_TAIL, FA_EPI, FA_FBC_RA, FA_FBD_RA, ZA_TR_FLUSH_BLOCK, SH96r, SH172r in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof V_INs as INs. pose proof V_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  assert (WS2 : ds_w_size (tail_st X1) = wsG) by (unfold tail_st; dsred; exact WS).
  assert (LBS2 : ds_lit_bufsize (tail_st X1) = lbG) by (unfold tail_st; dsred; exact LBS).
  assert (EST2 : ds_strstart (tail_st X1) = ds_strstart X1) by reflexivity.
  assert (EBS2 : ds_block_start (tail_st X1) = ds_block_start X1) by reflexivity.
  assert (ESN2 : ds_sym_next (tail_st X1) = ds_sym_next X1) by reflexivity.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA. open_D GD.

  zstep. zstep. zstep. sl. zstep. zs. zstep. zstep. zstep.
  eapply (evt_cut bosegs (fun ms' => ms' = MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5932))
             (wz (if ds_strstart X1 <? 2 then ds_strstart X1 else 2)) (wz 2) (wz (ds_strstart X1)) (wz (dl_As L + 5888)) x15 x16 x17 (wz (dl_As L + 88)) (wz SHB)
             x20 x21 (wz (dl_As L + 128)) x23 x24 (wz (dl_As L + 160)) (wz (dl_As L + 140)) x27 x28 x29 x30 x31)
        F (wz 0x923c0) fc None _ (seg_rom bosegs))).
  { zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    - apply evt_done. replace (ds_strstart X1 <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    - zstep. apply evt_done. replace (ds_strstart X1 <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  intros ms' ->.
  assert (Rins : 0 <= (if ds_strstart X1 <? 2 then ds_strstart X1 else 2) <= 2) by (destruct (Z.ltb_spec (ds_strstart X1) 2); lia).
  ck3. sl. zstep. zs. zstep.

  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    assert (W2 : WI mb (tail_st X1) m1 j32 (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [exn_5; exact GA | exact GB| exact GC| exn_5; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }

  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    zstep. ck3. sl. zs.
    zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
    +
      zstep. apply evt_done. eexists. split; [exact W2|]. right. left. split; [lia|]. split; [cbn [ds_sym_next tail_st set_insert] in KS |- *; lia|]. exn_3. reflexivity.
    +
      specialize (FOKD ltac:(lia) ltac:(lia)).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG (tail_st X1) 0 wsG FOKD WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG (tail_st X1) 0 lbG FOKD LBS2) as (FBS & BI & Rdiff & Rbs & _).
      rewrite EST2, EBS2 in *. assert (RBS : - 2^63 <= ds_block_start X1 < 2^63) by lia.
      zstep. zstep. zstep. zstep. sl. zs.
      zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia).
      *
        assert (NEG : ds_block_start X1 < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
        zstep. zstep. zstep. zstep.
        first [rewrite (sub_guardB (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard (ds_strstart X1) (ds_block_start X1)) by lia]. gF.
        zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. eexists.
        unfold bufvA. rewrite (EBN NEG), ELEN.
        first [ replace (wz (ds_strstart X1 + - Z.land (ds_block_start X1) 18446744073709551615)) with (wz (ds_strstart X1 - ds_block_start X1))
                  by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia)
              | replace (ds_strstart X1 + - ds_block_start X1) with (ds_strstart X1 - ds_block_start X1) by lia ].
        reflexivity.
      *
        assert (POS : 0 <= ds_block_start X1) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
        open_winGs Gwin.
        zstep. zstep. zstep. sl. zstep. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
        replace (Z.land (ds_block_start X1) 4294967295) with (ds_block_start X1)
          by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        zstep. gF. zstep. zstep. zstep. gX.
        zstep. zstep. zstep.
        first [rewrite (sub_guardB_pos (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guardB (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard_pos (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard (ds_strstart X1) (ds_block_start X1)) by lia]. gT.
        zstep. zstep. zstep.
        apply evt_done. eexists. split; [exact W2|]. right. right. split; [lia|]. split; [lia|]. eexists.
        unfold bufvA. rewrite (EBP POS), ELEN.
        replace (ds_strstart X1 + - ds_block_start X1) with (ds_strstart X1 - ds_block_start X1) by lia.
        reflexivity.
  -
    specialize (FOKC ltac:(lia)).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.fbo_buf_okG (tail_st X1) 1 wsG FOKC WS2 ltac:(geo_facts; lia)) as (BOK & ELEN & EBP & EBN).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.flush_ok_fboG (tail_st X1) 1 lbG FOKC LBS2) as (FBS & BI & Rdiff & Rbs & _).
    rewrite EST2, EBS2 in *. assert (RBS : - 2^63 <= ds_block_start X1 < 2^63) by lia.
    zstep. zstep. zstep. zstep. sl. zs.
    zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia; try (change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia).
    +
      assert (NEG : ds_block_start X1 < 0) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
      zstep. zstep. zstep. zstep.
      first [rewrite (sub_guardB (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard (ds_strstart X1) (ds_block_start X1)) by lia]. gF.
      zstep. zstep. zstep.
      apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. eexists.
      unfold bufvA. rewrite (EBN NEG), ELEN.
      first [ replace (wz (ds_strstart X1 + - Z.land (ds_block_start X1) 18446744073709551615)) with (wz (ds_strstart X1 - ds_block_start X1))
                by (apply Z_to_bv_eqm; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; change (2^64) with 18446744073709551616; Z.div_mod_to_equations; lia)
            | replace (ds_strstart X1 + - ds_block_start X1) with (ds_strstart X1 - ds_block_start X1) by lia ].
      reflexivity.
    +
      assert (POS : 0 <= ds_block_start X1) by (first [lia | change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia]).
      open_winGs Gwin.
      zstep. zstep. zstep. sl. zstep. zs. zstep. zstep. rewrite ?Z.mod_small by lia.
      replace (Z.land (ds_block_start X1) 4294967295) with (ds_block_start X1)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      zstep. gF. zstep. zstep. zstep. gX.
      zstep. zstep. zstep.
      first [rewrite (sub_guardB_pos (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guardB (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard_pos (ds_strstart X1) (ds_block_start X1)) by lia | rewrite (sub_guard (ds_strstart X1) (ds_block_start X1)) by lia]. gT.
      zstep. zstep. zstep.
      apply evt_done. eexists. split; [exact W2|]. left. split; [lia|]. eexists.
      unfold bufvA. rewrite (EBP POS), ELEN.
      replace (ds_strstart X1 + - ds_block_start X1) with (ds_strstart X1 - ds_block_start X1) by lia.
      reflexivity.
Qed.
End TLG.
Arguments tailpostG : clear implicits.

Section STGG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma stage_tail : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= flush <= 5 -> 0 <= ds_strstart X1 <= 65536 -> ds_w_size X1 = wsG -> ds_lit_bufsize X1 = lbG -> 0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> flush_ok (tail_st X1) 1) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> flush_ok (tail_st X1) 0) ->
  (flush = 4 -> FKSC RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k (tail_st X1)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> FKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k 1 (tail_st X1)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> FKSD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k (tail_st X1)) ->
  FKTL RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 HFL SS WS LBS RSN FOKC FOKD KC KR KD.
  unfold FKTL. intros until c. intros SINV Hc.
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (deg_live _ _ _ _ _ _ _ _ _ ENV) as LV. pose proof (deg_low _ _ _ _ _ _ _ _ _ ENV) as LOW.
  pose proof (FINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me SPH ONO _ _ _ _ _ _ _ _ _ _ _ SINV) as AM.
  pose proof (WINVF_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me _ _ _ _ _ _ _ _ _ _ _ SINV) as W0.
  pose proof BEL as BEL'. below_openAG BEL'. unfold ZA_FAST_STACK, RT_STACK in LO.
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof (fastA_tailg RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
                m X1 x1 x5 x6 x7 x8 x10 x11 x12 x13 x15 x16 x17 x20 x21 x23 x24 x27 x28 x29 x30 x31 F fc m j32 zp1 zp2 zp3 zresv AM W0 HFL SS WS LBS RSN FOKC FOKD) as W.
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (m1 & W1 & [(F4 & y14 & ->)|[(F4 & S0 & y11 & y12 & y13 & ->)|(F4 & S0 & y14 & ->)]]) & Hc1'); clear Hc1.
  - pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    eapply (KC F4); [exact SINV1| exact Hc1'].
  - pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    assert (S0' : ds_sym_next X1 = 0) by (unfold tail_st in S0; exact S0).
    eapply (KR F4 S0'); [exact SINV1| exact Hc1'].
  - pose proof (FINVA_of_WINVF RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me LOS SPH LAY BEL IO ONO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W1) as SINV1.
    assert (S0' : ds_sym_next X1 <> 0) by (unfold tail_st in S0; exact S0).
    eapply (KD F4 S0'); [exact SINV1| exact Hc1'].
Qed.
End STGG.
