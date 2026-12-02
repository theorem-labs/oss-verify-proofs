(* W5BD clone (                         ,                       ): W5BR/G/Zg_fastA_ins.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fastA_ins.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fastA_ins.v from live:BOBB/Zg_fastA_ins.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb ff0caf2f722d39a8e96b94b16af2b9b7 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_dist1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_dist2.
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

Lemma hash_machR : forall s ih c hsh hm, ds_hash_shift s = hsh -> ds_hash_mask s = hm -> 0 <= hsh < 32 -> 0 <= hm < 2^31 ->
  Z.land (Z.lxor (bv_swrap 32 (Z.shiftl ih hsh) mod 18446744073709551616) (c mod 18446744073709551616)) hm
  = update_hash s ih c.
Proof.
  intros s ih c hsh hm <- <- H1 H2. rewrite <- (P.Z_slow_model.hash_mach s ih c H1 H2).
  rewrite (Z.mod_small (ds_hash_shift s) 32) by lia. reflexivity.
Qed.

Ltac st16 ARR a n A idx v EQ :=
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

Section INS.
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
Local Notation KDEC' := (KDEC L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma I_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma I_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma I_INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma I_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRF, FRMF, fastA_slots, slowA_saved, wnot in FRL; cbn [app] in FRL.

Definition EHF (Q : machine_state -> Prop) (mb : mem) (pc : Z) (X : deflate_state) (j32 : word) : Prop :=
  forall (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (fastRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bosegs)).

Definition insRA (Y : deflate_state) (hsh se : Z) (x1 x10 x11 x13 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -320)) gp tp (wz hsh) (wz (ds_strstart Y + 1)) (wz (dl_Aw L)) (SH112r L) (wz (dl_As L + 172)) x10 x11
      (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x13 (wz se) (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz (ds_ins_h Y))
      (wz (dl_As L + 88)) (wz SHB) (wz (dl_As L + 112)) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (wz (dl_As L + 120))
      (wnot (dl_Aw L)) x29 x30 x31.

Definition KINSA (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (hsh sn se : Z) : Prop :=
  forall (x1 x10 x11 x13 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Y m (wz sn) (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (insRA Y hsh se x1 x10 x11 x13 x29 x30 x31) F (wz FA_INSL) fc None m (seg_rom bosegs)).

Definition KIXA (Q : machine_state -> Prop) (mb : mem) (Yf : deflate_state) (sn se : Z) : Prop :=
  forall (x1 x5 x7 x10 x11 x13 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb Yf m (wz sn) (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bosegs Q (MS (mkR x1 (wz (sp + -320)) gp tp x5 (wz (ds_strstart Yf + 1)) x7 (SH112r L) (wz (dl_As L + 172)) x10 x11
                           (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x13 (wz se) x15 x16 x17
                           (wz (dl_As L + 88)) (wz SHB) (wz (dl_As L + 112)) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (wz (dl_As L + 120))
                           x28 x29 x30 x31)
                    F (wz FA_INSX) fc None m (seg_rom bosegs)).

Lemma fastA_ins0 : forall (Q : machine_state -> Prop) (mb : mem) (T : deflate_state) (sn se : Z),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  ILIFG wsG hsG T -> 1 <= ds_match_length T <= 258 -> ds_strstart T <= 2 * wsG ->
  KINSA Q mb (set_match_length T (ds_match_length T - 1)) (ds_hash_shift T) sn se ->
  KDEC' Q mb FA_INS T sn se.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Q mb T sn se AM HI Rml Rss65 HK. unfold KDEC. intros until zresv. intros W. winv_intro W.
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & RHSg).
  unfold KINSA, insRA, FA_INSL in HK. unfold fastRA, FA_INS, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(sp + -288, sp + -280); (dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  open_DSTAGs ST. open_A GA.
  rewrite Rhm, Rwm in GA.
  zstep. sl.
  zstep.
  zstep. zs.
  zstep. sl.
  zstep. zstep. zs. sl.
  zstep. zstep. zs. sl.
  zstep. zs. zstep. zstep. brF.
  zstep. zstep. zstep. sl.
  zstep. zs. zstep. brF.
  zstep. zs.
  tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  replace (wz (ds_strstart T + 1)) with (wz (ds_strstart (set_match_length T (ds_match_length T - 1)) + 1)) by reflexivity.
  replace (wz (ds_ins_h T)) with (wz (ds_ins_h (set_match_length T (ds_match_length T - 1)))) by reflexivity.
  unfold wnot in HK. rewrite ?(zb_lxor_ones (dl_Aw L)) in HK |- * by lia.
  eapply HK.
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - constructor; [exn_5; unfold dsA_cells; dsred; rewrite <- ?Rhm, <- ?Rwm; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma fastA_insl : forall (n : nat) (Q : machine_state -> Prop) (mb : mem) (Y : deflate_state) (hsh sn se : Z),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  ILIFG wsG hsG Y -> ds_hash_shift Y = hsh -> ds_match_length Y = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart Y + Z.of_nat n + 2 < 2 * wsG ->
  KIXA Q mb (deflate_fast_insert n Y) sn se ->
  KINSA Q mb Y hsh sn se.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction n as [|n IH]; intros Q mb Y hsh sn se AM HI EHS MLn N1 N258 SSn KEXIT; [lia|].
  unfold KINSA. intros until zresv. intros W.
  destruct (ILIF_stepG wsG hsG Y HI) as (HI' & ESS' & EML').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & RHSg).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs. pose proof I_INw as INw. pose proof I_INp as INp. pose proof I_INh as INh.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).

  assert (FIN : forall (hv : Z) (x1 x11 x13 x29 x30 x31 : word) (mm : mem) (zq1 zq2 zq3 : list byte) (zqv : word),
    hv = ds_ins_h (insl_st Y) ->
    WI mb (insl_st Y) mm (wz sn) (SH96r L) (SH172r L) zq1 zq2 zq3 zqv ->
    evt bosegs Q (MS (mkR x1 (wz (sp + -320)) gp tp (wz hsh) (wz (ds_strstart Y + 1)) (wz (dl_Aw L)) (SH112r L) (wz (dl_As L + 172)) (wz (ds_match_length Y - 1)) x11
                           (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x13 (wz se) (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3 + SHB)) (wz hv)
                           (wz (dl_As L + 88)) (wz SHB) (wz (dl_As L + 112)) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (wz (dl_As L + 120))
                           (wnot (dl_Aw L)) x29 x30 x31)
                    F (wz 0x91ad8) fc None mm (seg_rom bosegs))).
  { intros until zqv. intros -> W'. unfold SH96r, SH172r, SH112r, SH88r, SH120r, SH140r, wnot.
    zs.
    zstep. if_cases KX; zify_cond KX.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (fast_insert_more n' Y MLn) in KEXIT.
      pose proof (IH Q mb (insl_st Y) hsh sn se AM HI' ltac:(rewrite <- EHS; reflexivity) ltac:(rewrite EML', MLn; lia) ltac:(lia) ltac:(lia) ltac:(rewrite ESS'; lia) KEXIT) as IHX.
      unfold KINSA, insRA, FA_INSL, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r, wnot in IHX. rewrite ESS' in IHX.
      replace (ds_strstart Y + 1 + 1) with (ds_strstart Y + 2) in IHX by lia.
      eapply IHX. exact W'.
    -
      assert (N0 : n = 0%nat) by (rewrite MLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (fast_insert_last Y MLn) in KEXIT.
      zstep. unfold KIXA, FA_INSX, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r in KEXIT. rewrite ESS' in KEXIT.
      replace (ds_strstart Y + 1 + 1) with (ds_strstart Y + 2) in KEXIT by lia. eapply KEXIT. exact W'. }

  winv_intro W. unfold insRA, FA_INSL, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r, wnot in *. unfold slow_W in MU, AM |- *.
  rewrite ?(zb_lxor_ones (dl_Aw L)) in FIN |- * by lia.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in QSs, Qsw.
  open_DSTAGs ST. open_A GA. open_winGs Gwin.
  rewrite Rhm, Rwm in GA.

  zstep. sl.
  zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
  zs.
  gF. zstep.
  ck3. sl.
  zstep. zstep.
  ld8 Gwin (ds_window Y) (2 * wsG) (dl_Aw L) (ds_strstart Y + 3) ltac:(apply Rwb; lia).
  sl.
  zstep. zs. sl.

  zstep. zstep. zstep.
  rewrite ?(Z.mod_small hsh 32) by lia.
  first [ rewrite (hash_machR (set_strstart Y (ds_strstart Y + 1)) (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3)) hsh (hsG - 1)) by (dsred; lia)
        | rewrite <- EHS, <- Rhm; rewrite (P.Z_slow_model.hash_mach Y (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3))) by lia;
          change (update_hash Y) with (update_hash (set_strstart Y (ds_strstart Y + 1))) ].
  pose proof (update_hash_range (set_strstart Y (ds_strstart Y + 1)) (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3)) ltac:(dsred; lia)) as Rhv.
  dsred_in Rhv. rewrite Rhm in Rhv.
  remember (update_hash (set_strstart Y (ds_strstart Y + 1)) (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 3))) as h eqn:Eh.
  zs.

  tr_groupsAGs MUs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    pose proof (P.Z_slow_kit.box _ (proj1 (fine_passiveA L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _ _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM))) as BZS1;
    pose proof (P.Z_slow_kit.box _ (proj2 (fine_passiveA L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _ _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM))) as BOUT1;
    pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * wsG); (dl_Ah L, dl_Ah L + 2 * hsG)] m1) as MUg end.
  clear MUs BZS BOUT.

  zstep. zstep. sl.
  zs. zstep. zstep. rewrite (P.Z_slow_model.shl32_shr31 h) by lia. zstep.
  gF. zstep. zstep. zstep. gX. gF.
  zstep. al2 (dl_Ah L + 2 * h). gF.
  ck3. sl.
  zstep. zstep. sl.
  open_u16Gs Ghead. open_u16Gs Gprev. pose proof (lnag_head _ LENS) as Lhead. pose proof (lnag_prev _ LENS) as Lprev.
  ld16 Ghead (ds_head Y) hsG (dl_Ah L) h ltac:(apply Rhb; lia).
  pose proof (Rhb h ltac:(lia)) as Rhh.

  zstep. zstep. zs. sl.
  zs. zstep.
  rewrite ?(Z.land_comm (wsG - 1) (ds_strstart Y + 1)).
  pose proof (LmatchModel.land_upper_both (ds_strstart Y + 1) (wsG - 1) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart Y + 1) (wsG - 1)) as pi eqn:Epi.
  zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  zstep.
  gF. zstep. zstep. zstep. gX. gF.
  zstep. al2 (dl_Ap L + 2 * pi). gF.
  ck3. sl.
  pose proof (lag_zp _ _ _ _ _ LAY) as Qzp. pose proof (lag_sp _ _ _ _ _ LAY) as Qsp. pose proof (lag_wp _ _ _ _ _ LAY) as Qwp. pose proof (lag_ph _ _ _ _ _ LAY) as Qph.
  unfold apart, sh_apart in Qzp, Qsp, Qwp, Qph.
  st16 Gprev (ds_prev Y) wsG (dl_Ap L) pi (arr_get (ds_head Y) h) ltac:(reflexivity).
  clear Qzp Qsp Qwp.
  gF.
  zstep. sl.
  pose proof (lag_zh _ _ _ _ _ LAY) as Qzh. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. pose proof (lag_wh _ _ _ _ _ LAY) as Qwh.
  unfold apart, sh_apart in Qzh, Qsh, Qwh.
  st16 Ghead (ds_head Y) hsG (dl_Ah L) h (wrap16 (ds_strstart Y + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  clear Qzh Qsh Qwh Qph.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Gprev3 : dprevGs bosegs mm L (set_prev Y (arr_set (ds_prev Y) pi (arr_get (ds_head Y) h))) wsG) by (unfold dprevGs, u16arr; dsred; exact Gprev);
    assert (Ghead3 : dheadGs bosegs mm L (set_head Y (arr_set (ds_head Y) h (wrap16 (ds_strstart Y + 1)))) hsG) by (unfold dheadGs, u16arr; dsred; exact Ghead) end.
  clear Gprev Ghead.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L, dl_As L + 212)] mm) as MU4 end.

  zstep. sl.
  zs. zs. zs.

  tr_groupsAGs MUg. tr_groupsAGs MU4.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUg BZS1 BOUT1 ROOM ZS2 OUT2.
  subst h pi. replace (ds_strstart Y + 3) with (ds_strstart Y + 1 + 2) in * by lia.
  eapply FIN; [unfold insl_st, ins_str; cbv zeta; dsred; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  + unfold insl_st, ins_str. cbv zeta. constructor; [exn_5; unfold dsA_cells; dsred; rewrite <- ?Rhm, <- ?Rwm; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | unfold dwinGs; dsred; exact Gwin| dsred; rewrite ?Rwm; exact Gprev3| dsred; exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
  + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma fastA_iexit : forall (Q : machine_state -> Prop) (mb : mem) (Yf : deflate_state) (sn se : Z),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  0 <= ds_strstart Yf <= 2 * wsG -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> EHF Q mb FA_HEAD (set_strstart Yf (ds_strstart Yf + 1)) (wz sn)) ->
  (sn = se -> EHF Q mb FA_FBA (set_strstart Yf (ds_strstart Yf + 1)) (wz sn)) ->
  KIXA Q mb Yf sn se.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Q mb Yf sn se AM Rss Rsn Rse KH0 KA0. unfold KIXA. intros until zresv. intros W. winv_intro W.
  unfold EHF, fastRA, FA_HEAD, FA_FBA, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r in KH0, KA0. unfold FA_INSX, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  open_DSTAGs ST. open_A GA.
  zstep. sl.
  zs. zstep.
  tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_strstart Yf (ds_strstart Yf + 1)) mm (wz sn) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
  zstep. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by lia.
  - eapply (KH0 ltac:(lia)). exact W2.
  - zstep. eapply (KA0 ltac:(lia)). exact W2.
Qed.

Lemma fastA_noins : forall (Q : machine_state -> Prop) (mb : mem) (T : deflate_state) (sn se : Z),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  ILIFG wsG hsG T -> 0 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * wsG -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> forall j32, EHF Q mb FA_HEAD (noins_st T) j32) ->
  (sn = se -> forall j32, EHF Q mb FA_FBA (noins_st T) j32) ->
  KDEC' Q mb FA_NOINS T sn se.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Q mb T sn se AM HI Rml SS2 Rsn Rse KH0 KA0. unfold KDEC. intros until zresv. intros W. winv_intro W.
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & RHSg).
  unfold EHF, fastRA, FA_HEAD, FA_FBA, SH96r, SH172r, SH112r, SH88r, SH120r, SH140r, SH128r, SH160r in KH0, KA0.
  unfold fastRA, FA_NOINS, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof I_INs as INs. pose proof I_INw as INw.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_sw _ _ _ _ _ LAY) as Qsw. unfold apart in QSs, Qsw.
  open_DSTAGs ST. open_A GA. open_winGs Gwin.
  rewrite Rhm in GA.
  zstep. sl.
  zstep. zs. zstep. zs.
  zstep. sl.
  zs.
  zstep. zstep. zstep. sl.
  zstep. zs.
  zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
  gF. zstep. zstep. zstep. gX. gF.
  ck3. sl.
  zstep. zstep.
  ld8 Gwin (ds_window T) (2 * wsG) (dl_Aw L) (ds_strstart T + ds_match_length T) ltac:(apply Rwb; lia).
  sl.
  zs.
  zstep. zstep. sl.
  zstep. zs. zstep. zstep. brF.
  zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
  zstep. try rewrite (zb_lxor_ones (dl_Aw L)) by lia. gF.
  zstep.
  ck3. sl.
  zstep. zstep.
  ld8 Gwin (ds_window T) (2 * wsG) (dl_Aw L) (ds_strstart T + ds_match_length T + 1) ltac:(apply Rwb; lia).
  zstep. sl.
  zstep. zs. sl.
  zstep. zstep. zstep.
  set (T2 := set_ins_h (set_match_length (set_strstart T (ds_strstart T + ds_match_length T)) 0) (arr_get (ds_window T) (ds_strstart T + ds_match_length T))).
  pose proof (Rwb (ds_strstart T + ds_match_length T) ltac:(lia)) as Rc0.
  rewrite (Z.mod_small (arr_get (ds_window T) (ds_strstart T + ds_match_length T)) 18446744073709551616) by lia.
  rewrite ?(Z.mod_small (ds_hash_shift T) 32) by lia.
  rewrite (hash_machR T2 (arr_get (ds_window T) (ds_strstart T + ds_match_length T)) (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1)) (ds_hash_shift T) (hsG - 1)
             ltac:(reflexivity) ltac:(subst T2; dsred; exact Rhm) ltac:(lia) ltac:(lia)).
  pose proof (update_hash_range T2 (arr_get (ds_window T) (ds_strstart T + ds_match_length T)) (arr_get (ds_window T) (ds_strstart T + ds_match_length T + 1))
                ltac:(subst T2; dsred; pose proof (Rwb (ds_strstart T + ds_match_length T) ltac:(lia)); lia)) as Rhv.
  subst T2. dsred_in Rhv. rewrite Rhm in Rhv.
  remember (update_hash _ _ _) as h eqn:Eh.
  zs.
  tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (noins_st T) mm j32 (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) zp1 zp2 zp3 zresv) end.
  { unfold noins_st. cbv zeta. dsred. subst h.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - constructor; [exn_5; unfold dsA_cells; dsred; rewrite <- ?Rhm; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
  zstep. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by lia.
  - eapply (KH0 ltac:(lia)). exact W2.
  - zstep. eapply (KA0 ltac:(lia)). exact W2.
Qed.
End INS.
Arguments EHF : clear implicits.
Arguments KINSA : clear implicits.
Arguments KIXA : clear implicits.
