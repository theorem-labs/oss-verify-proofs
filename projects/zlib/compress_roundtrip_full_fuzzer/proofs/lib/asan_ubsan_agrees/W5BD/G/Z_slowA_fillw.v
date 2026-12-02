(* W5BD clone (                         ,                       ): W5BR/G/Z_slowA_fillw.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_slowA_fillw.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_slowA_fillw.v from live:BOBB/Z_slowA_fillw.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 6f2fc14f61b3f9b12b0f62958423393e *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow2.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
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

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac pg := match goal with |- ?g => idtac g end.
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

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (flush : Z) (rest0 : list byte) (lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
(* B 1.4 (                        DEV d1): every statement re-derived from        over the 1.4 code (w14/slow/p1..p3):
   the head block keeps (s + 144 / 120 / 96 / 112 / 88 / 128 / 172) >> 3 in s3 / s4 / s5 / s6 / s7 / s8 / s10 and stores
   only slot 216 ((s + 140) >> 3); slots 144 / 152 / 160 / 192 are written on the NOHASH path instead.
   d2: f2lo's munch is the two-region form kit3's SINVA_frst takes (       's, (sp - 224, sp - 168) and the state). *)
Let FRM j144 j152 j160 j192 j216 := slowA_slots L flush j144 j152 j160 j192 j216 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.

Let FRMh j144 j152 j160 j192 := FRM j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)).

Lemma F_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma slowA_head_lo : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 j216 : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRM j144 j152 j160 j192 j216) -> mem_inv bosegs m -> ds_lookahead X < 262 -> 0 <= ds_lookahead X ->
  evt bosegs (fun ms => exists m',
      ms = MS (mkR (wz SL_FILL_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (dl_As L + 172)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16 x17 (wz (dl_As L + 184))
                   (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                   (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (dl_As L + 128)) (wz (Z.shiftr (dl_As L + 172) 3)) x27
                   (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
              F (wz ZA_FILL_WINDOW) fc None m' (seg_rom bosegs)
      /\ munch (slow_W L wsG hsG lbG rest0 lo sp) m m' /\ wmono bosegs m m' /\ rw_cells bosegs m' (sp + -368) (FRMh j144 j152 j160 j192)
      /\ munch [(sp + -152, sp + -144)] m m' /\ mem_inv bosegs m')
    (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27) F (wz SL_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j216. intros AM ST FRL MI LA L0. unfold FRMh, FRM, slowRA, slowA_slots, slowA_saved, SL_HEAD, SL_FILL_RA, ZA_FILL_WINDOW in *. cbn [app] in FRL |- *.
  pose proof (munch_refl [(sp + -152, sp + -144)] m) as MUf.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl (slow_W L wsG hsG lbG rest0 lo sp) m) as MU. pose proof (wmono_refl bosegs m) as WM. unfold slow_W in MU, AM |- *.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs.
  xsteps_to 0x92bc8%Z.
  zstep. brF.
  xsteps_to 0x92bd0%Z. zstep.
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact FRL|]. split; [exact MUf| assumption].
Qed.

Lemma slowA_head_hi : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 j216 : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRM j144 j152 j160 j192 j216) -> mem_inv bosegs m -> 262 <= ds_lookahead X -> ds_lookahead X < 2^31 ->
  evt bosegs (fun ms => exists m',
      ms = MS (slowRA L sp gp tp x5 x6 x7 (wz (ds_lookahead X)) (wz 261) x12 x13 x14 x15 x16 x17
                      (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                      (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) x27)
              F (wz SL_HASHQ) fc None m' (seg_rom bosegs)
      /\ munch (slow_W L wsG hsG lbG rest0 lo sp) m m' /\ wmono bosegs m m' /\ rw_cells bosegs m' (sp + -368) (FRMh j144 j152 j160 j192)
      /\ munch [(sp + -152, sp + -144)] m m' /\ mem_inv bosegs m')
    (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x26 x27) F (wz SL_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j216. intros AM ST FRL MI LA LB. unfold FRMh, FRM, slowRA, slowA_slots, slowA_saved, SL_HEAD, SL_HASHQ in *. cbn [app] in FRL |- *.
  pose proof (munch_refl [(sp + -152, sp + -144)] m) as MUf.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl (slow_W L wsG hsG lbG rest0 lo sp) m) as MU. pose proof (wmono_refl bosegs m) as WM. unfold slow_W in MU, AM |- *.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs.
  xsteps_to 0x92bc8%Z.
  zstep. brT.
  apply evt_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact FRL|]. split; [exact MUf| assumption].
Qed.

Definition fillRA (L : dlay) (sp : Z) (gp tp : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz SL_FILL_RA) (wz (sp + -368)) gp tp x5 x6 x7 (wz SHB) (wz (s + 172)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184))
      (wz (Z.shiftr (s + 144) 3)) (wz (Z.shiftr (s + 120) 3)) (wz (Z.shiftr (s + 96) 3)) (wz (Z.shiftr (s + 112) 3)) (wz (Z.shiftr (s + 88) 3))
      (wz (Z.shiftr (s + 128) 3)) (wz (s + 128)) (wz (Z.shiftr (s + 172) 3)) x27 x28 x29 x30 x31.

Lemma slowA_f2ret : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRMh j144 j152 j160 j192) ->
  0 <= ds_lookahead X < 262 -> flush = 0 ->
  evt bosegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -368)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz SL_EPI) fc None m (seg_rom bosegs))
    (MS (fillRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31) F (wz SL_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j192. intros HA ST FRL LA F0. unfold FRMh, FRM, fillRA, slowA_slots, slowA_saved, SL_FILL_RA, SL_EPI in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs. zstep. zstep. subst flush. zstep. if_false. zstep. zstep. brF. zstep. zstep. zstep.
  apply evt_done. exn_27. reflexivity.
Qed.

Lemma slowA_f2tail : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRMh j144 j152 j160 j192) ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt bosegs (fun ms => ms = MS (fillRA L sp gp tp x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (dl_As L + 168)))
                             F (wz SL_TAIL) fc None m (seg_rom bosegs))
    (MS (fillRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31) F (wz SL_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j192. intros HA ST FRL L0 F1 FR. unfold FRMh, FRM, fillRA, slowA_slots, slowA_saved, SL_FILL_RA, SL_TAIL in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs. rewrite L0. zstep. zstep. zstep. brT. zstep. if_false. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma slowA_f2hash : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRMh j144 j152 j160 j192) ->
  3 <= ds_lookahead X -> ds_lookahead X < 2^31 -> (flush <> 0 \/ 262 <= ds_lookahead X) -> 0 <= flush < 2^32 ->
  evt bosegs (eq (MS (slowRA L sp gp tp x5 x6 x7 (wz (ds_lookahead X)) (wz 3) x12 x13 x14 x15 x16 x17
                          (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                          (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) x27)
                   F (wz SL_HASHQ) fc None m (seg_rom bosegs)))
    (MS (fillRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31) F (wz SL_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j192. intros HA ST FRL L3 LB FL FR. unfold FRMh, FRM, fillRA, slowRA, slowA_slots, slowA_saved, SL_FILL_RA, SL_HASHQ in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. sl. zstep. zs. zstep. zstep.
  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [| zstep; zstep; brT].
  all: zstep; brT.
  all: zstep; zstep; zstep; zstep; zstep; zstep; sl; zstep; zs; zstep.
  all: zstep; brF.
  all: apply evt_done; reflexivity.
Qed.

Lemma slowA_f2lo : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) m m' -> wmono bosegs m m' -> ART RT Σ m') -> mem_inv bosegs m -> stk bosegs m lo (sp + -368) ->
  DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -368) (FRMh j144 j152 j160 j192) ->
  1 <= ds_lookahead X <= 2 -> flush <> 0 -> 0 <= flush < 2^32 -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2^32 ->
  evt bosegs (fun ms => exists m' (y10 y12 y13 : word),
      ms = MS (slowRA L sp gp tp x5 x6 x7 y10 (wz 0) y12 y13 (wz (ds_match_length X)) (wz (dl_As L + 160)) (wz (ds_match_length X)) (wz (dl_As L + 164))
                      (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3))
                      (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB)))
              F (wz (if 3 <=? ds_match_length X then 0x92f84 else SL_LITQ)) fc None m' (seg_rom bosegs)
      /\ munch (slow_W L wsG hsG lbG rest0 lo sp) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (sp + -368)
      /\ DSTAGs haI bosegs m' L (prev_st X) wsG hsG lbG
      /\ rw_cells bosegs m' (sp + -368) (FRM (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                                          (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)))
      /\ munch [(sp + -224, sp + -168); (dl_As L, dl_As L + 212)] m m')
    (MS (fillRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31) F (wz SL_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j192. intros AM MI STK ST FRL L12 F1 FR Rml Rms. unfold FRMh, FRM, fillRA, slowRA, slowA_slots, slowA_saved, SL_FILL_RA, SL_LITQ in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof F_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl (slow_W L wsG hsG lbG rest0 lo sp) m) as MU. pose proof (wmono_refl bosegs m) as WM. unfold slow_W in MU, AM |- *.
  open_DSTAGs ST. open_A GA.
  pose proof (munch_refl [(sp + -224, sp + -168); (dl_As L, dl_As L + 212)] m) as MUf.
  zstep. zstep. sl. zstep. zs. zstep. zstep.
  zstep. brT. zstep. brT.
  zstep. zstep. zstep. zstep. zstep. zstep. sl. zstep. zs.
  zstep. zstep. brT.

  zstep.
  zstep. zs. zstep. zstep. zs. zstep. sl. zstep. zs. zs. ck3. zs. sl. zstep. zs.
  zstep. ck3. sl. zstep. ck3. zs. sl. zstep. zs. zs.
  zstep. if_true.
  zstep. sl. zs. rewrite (sx32_wz (ds_match_length X)) by lia. zstep.
  tr_groupsAGs MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTAGs haI bosegs mm L (prev_st X) wsG hsG lbG)
      by (unfold prev_st; constructor; [exn_5; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac; apply P.Z_slow_kit.le4_sx32_wz; lia]
            | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc
            | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY0| assumption| assumption]) end.
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - replace (3 <=? ds_match_length X) with false by (symmetry; apply Z.leb_gt; lia).
    apply evt_done. exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ST1|]. split; [exact FRL| exact MUf].
  - replace (3 <=? ds_match_length X) with true by (symmetry; apply Z.leb_le; lia).
    apply evt_done. exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ST1|]. split; [exact FRL| exact MUf].
Qed.

End FW.
