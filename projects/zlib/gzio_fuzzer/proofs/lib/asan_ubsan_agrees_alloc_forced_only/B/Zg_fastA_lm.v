(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 183 of its 217 lines of code are new or changed and 413 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_lm.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFast2 RefDeflFastM RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_lmatchA Z_lmatchA2 Z_bkit Z_slowA_defs Z_slowA_pass Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit Zg_fastA_hash.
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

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

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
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

Section LMS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVF L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma FM_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma FM_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma FM_INp : In (dl_Ap L, 65536) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.

Definition EDL (Q : machine_state -> Prop) (mb : mem) (s' : deflate_state) : Prop :=
  forall (x1 x5 x6 x11 x12 x13 x14 x15 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb s' m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_match_length s')) x11 x12 x13 x14 x15 (wz (dl_As L + 5888)) x17
                            (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz (if 3 <=? ds_match_length s' then FA_DIST else FA_LIT)) fc None m (seg_rom bsegs)).

Definition EMT (Q : machine_state -> Prop) (mb : mem) (s' : deflate_state) : Prop :=
  forall (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb s' m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) x10 x11 x12 x13 x14 x15 x16 x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz FA_MTEST) fc None m (seg_rom bsegs)).

Lemma fastA_mtest : forall (Q : machine_state -> Prop) (mb : mem) (s : deflate_state),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  0 <= ds_match_length s <= 258 ->
  EDL Q mb s -> EMT Q mb s.
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros Q mb s AM Rml HK. unfold EMT. intros until zresv. intros W.
  unfold EDL in HK. unfold fastRA, FA_DIST, FA_LIT, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in HK.
  unfold fastRA, FA_MTEST, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FM_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM).
  unfold FRF, FRMF, fastA_slots, slowA_saved, wnot in FRL. cbn [app] in FRL.
  unfold slow_W in MU, AM |- *.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep.
  if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - replace (3 <=? ds_match_length s) with false in HK by (symmetry; apply Z.leb_gt; lia). eapply HK. exact W.
  - replace (3 <=? ds_match_length s) with true in HK by (symmetry; apply Z.leb_le; lia). eapply HK. exact W.
Qed.

Lemma fastA_lmq : forall (Q : machine_state -> Prop) (mb : mem) (s : deflate_state) (hh : Z),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  ds_w_size s = 32768 -> 0 <= ds_strstart s <= 65536 -> 0 <= ds_match_length s <= 258 -> 0 <= hh < 65536 ->
  (lm_cond s hh = true -> lm_ok s hh) ->
  EDL Q mb (st_match s hh) ->
  EHX L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 Q mb s hh.
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros Q mb s hh AM WS Rss Rml Rhh LMOK HK. unfold EHX. intros until zresv. intros W.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FM_INs as INs. pose proof FM_INw as INw. pose proof FM_INp as INp.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU' : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).

  assert (CMT : st_match s hh = s -> EMT Q mb s).
  { intros EST. apply (fastA_mtest Q mb s AM Rml). rewrite <- EST at 1. rewrite EST in HK |- *. exact HK. }
  unfold EMT, fastRA, FA_MTEST, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in CMT.
  unfold FA_HHQ, fastRA, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r.
  pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM).
  unfold FRF, FRMF, fastA_slots, slowA_saved, wnot in FRL. cbn [app] in FRL.
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUF.
  pose proof ST as ST0. open_DST ST. open_A GA.
  zstep. if_cases KH0; zify_cond KH0; rewrite ?unsigned_lit in KH0 by lia.
  -
    assert (EST : st_match s hh = s) by (apply st_match_false; rewrite lm_cond_eq; replace (hh =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    eapply (CMT EST). exact W.
  - zstep. sl. zstep. zstep. zstep. zstep. zs. sl. zs. rewrite WS. zstep. rewrite ?bv_swrap32_id by lia. zstep. zstep.
    if_cases KD0; zify_cond KD0.
    + assert (CND : lm_cond s hh = true).
      { rewrite lm_cond_eq, WS. replace (hh =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (wrap32 (ds_strstart s - hh) <=? 32768 - 262) with true; [reflexivity|].
        symmetry. apply Z.leb_le. rewrite wrap32_mod. change (2^32) with 4294967296.
        Z.div_mod_to_equations. lia. }
      pose proof (LMOK CND) as LM.
      clear GA.
      zstep. zstep. zstep. zstep.
      clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
      pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs.
      call (longest_match_specA RT AF Σ L s hh lo (sp + -320)).
      1:{ exact ST0. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. }
      1:{ exact INs. } 1:{ exact INw. } 1:{ exact INp. }
      1:{ assumption. } 1:{ lia. } 1:{ exact LOS. } 1:{ lia. } 1:{ unfold dlay_below. lia. }
      1:{ exact LM. } 1:{ exact WS. } 1:{ reflexivity. } 1:{ reflexivity. }

      assert (Rrl : 0 <= snd (longest_match s hh) <= 258) by (unfold lm_ok in LM; decompose [and] LM; lia).
      destruct (longest_match_ms s hh) as (ms & Ems).
      pose proof (st_match_true s hh CND) as EST. rewrite Ems in EST, POST.
      remember (snd (longest_match s hh)) as rl eqn:Erl. clear Erl Ems.
      clear LENS LAY0 ST0. open_DST POST. open_A GA. dsred_in GA.
      zstep. zstep. zstep. sl.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L, dl_As L + 212)] mm) as MUf2 end.
      zs.
      zstep. zstep. zstep. zstep. zstep. zstep.
      remember (set_match_length (set_match_start s ms) rl) as sA eqn:EsA.
      lazymatch goal with |- context [MS _ _ _ _ _ ?mm _] =>
        destruct (fine_passiveA L inp rest0 lo sp SPH LAY BEL IO m mm _ _ _ _ _ MUF (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2];
        assert (W1 : WI mb sA mm j32 (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) zp1 zp2 zp3 zresv) end.
      { rewrite EsA. tr_groupsA MUf2. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|].
        split; [exact FRL|]. split.
        - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA
            | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
            | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
        - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
      rewrite EST in HK. unfold EDL, fastRA, FA_DIST, FA_LIT, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in HK.
      assert (EML : ds_match_length sA = rl) by (rewrite EsA; reflexivity). rewrite EML in HK.
      if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * replace (3 <=? rl) with true in HK by (symmetry; apply Z.leb_le; lia). eapply HK. exact W1.
      * replace (3 <=? rl) with false in HK by (symmetry; apply Z.leb_gt; lia). eapply HK. exact W1.
    +
      assert (EST : st_match s hh = s).
      { apply st_match_false. rewrite lm_cond_eq, WS.
        replace (wrap32 (ds_strstart s - hh) <=? 32768 - 262) with false; [rewrite andb_false_r; reflexivity|].
        symmetry. apply Z.leb_gt. rewrite wrap32_mod. change (2^32) with 4294967296.
        Z.div_mod_to_equations. lia. }
      eapply (CMT EST). exact W.
Qed.
End LMS.
