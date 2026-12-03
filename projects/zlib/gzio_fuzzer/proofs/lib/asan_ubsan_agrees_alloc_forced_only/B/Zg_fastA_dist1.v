(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 198 of its 236 lines of code are new or changed and 409 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_dist1.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool Znumtheory.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_lmatchA Z_lmatchA2 Z_bkit Z_slowA_defs Z_slowA_pass Z_slowA_dist1 Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit Zg_fastA_hash.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Definition dist_regF (ss ms : Z) : Z := bv_swrap 32 (ss - bv_unsigned (sx32 (wz ms))).

Lemma dist_regF_facts : forall ss ms, 0 <= ss <= 65536 -> 0 <= ms < 2^32 ->
  - 2^31 <= dist_regF ss ms < 2^31 /\ dist_regF ss ms mod 2^32 = (ss - ms) mod 2^32.
Proof.
  intros ss ms Hss Hms. unfold dist_regF.
  assert (E : bv_unsigned (sx32 (wz ms)) mod 2^32 = ms mod 2^32).
  { unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
    Z.div_mod_to_equations. lia. }
  remember (bv_unsigned (sx32 (wz ms))) as u eqn:Eu. clear Eu.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1F : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (dv mod 18446744073709551616)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E.
  assert (EW : bv_wrap 32 (dv mod 18446744073709551616) = e mod 2^32).
  { unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite <- E. change (2^32) with 4294967296.
    Z.div_mod_to_equations. lia. }
  rewrite EW. pose proof (Z.mod_pos_bound e (2^32) ltac:(lia)) as R. remember (e mod 2^32) as u eqn:Eu.
  assert (RS : 0 <= Z.shiftr u 8 < 2^24) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  rewrite bv_swrap32_id by lia. rewrite unsigned_lit by lia.
  unfold wrap8, wrap16, wrap32. change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite <- Eu. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^16) with 65536. change (2^8) with 256. Z.div_mod_to_equations. lia.
Qed.

Lemma tally_dd64s : forall dv e, dv mod 2^32 = e mod 2^32 ->
  ((dv + -1) mod 18446744073709551616) mod 65536 = (e + -1) mod 2^16.
Proof.
  intros dv e E. change (2^16) with 65536. change 18446744073709551616 with (2^64).
  rewrite <- (Zmod_div_mod 65536 (2^64) (dv + -1)) by (try lia; exists (2^48); reflexivity).
  rewrite (Zmod_div_mod 65536 (2^32) (dv + -1)) by (try lia; exists 65536; reflexivity).
  rewrite (Zmod_div_mod 65536 (2^32) (e + -1)) by (try lia; exists 65536; reflexivity).
  rewrite <- (Z.add_mod_idemp_l dv (-1) (2^32)) by lia. rewrite <- (Z.add_mod_idemp_l e (-1) (2^32)) by lia. rewrite E. reflexivity.
Qed.

Section D1.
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
Lemma D_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma D_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma D_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Lemma D_ORlc : shz_or RT Σ Z_LENGTH_CODE 256. Proof. apply (shz_or_lits RT AF Σ _ 256 _ acc_lits_length_code); unfold Z_LENGTH_CODE; lia. Qed.
Lemma D_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRF, FRMF, fastA_slots, slowA_saved, wnot in FRL; cbn [app] in FRL.

Definition KT1B (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb (tdist1 X) m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz Z_DIST_CODE) (wz (tdist_D X)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB))
                            (wz (tdist_D X * 281474976710656)) x15 x16 x17
                            (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz FA_T1B) fc None m (seg_rom bsegs)).

Lemma fastA_tdist1 : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x6 x11 x12 x13 x14 x15 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
  trip_inv X -> 3 <= ds_match_length X -> 1 <= ds_lookahead X <= 65536 -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  KT1B Q mb X ->
  evt bsegs Q (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_match_length X)) x11 x12 x13 x14 x15 (wz (dl_As L + 5888)) x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz FA_DIST) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W SV ML3 RLA WS LBS HK. winv_intro W. unfold fastRA, FA_DIST, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r in *. unfold KT1B, FA_T1B in HK.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  destruct (dlayA_ranges haI L LAY) as ((Rs0' & _ & Rs47') & (Rw0' & _ & Rw47') & (Rp0' & _ & Rp47') & (Rh0' & _ & Rh47') & (Rb0' & _ & Rb47') & (RS0' & _ & RS47' & RStop')).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof D_INs as INs. pose proof D_INw as INw. pose proof D_INb as INb. pose proof D_ORlc as ORlc. pose proof D_ORdc as ORdc. unfold Z_LENGTH_CODE in ORlc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ LENS) as Lpend. pose proof (ln_ltf _ LENS) as Lltf.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. unfold apart, sh_apart in Qsb, Qzb.

  zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. zs. sl.
  ck3. zstep. if_true.
  zstep. ck3. zs. zstep. zs. sl.

  zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF.
  ck3. sl.
  zstep.
  destruct (dist_regF_facts (ds_strstart X) (ds_match_start X) ltac:(lia) Rms) as [Rdv Edv]. unfold dist_regF in Rdv, Edv.
  rewrite ?(unsigned_lit (ds_strstart X)) by lia. rewrite ?(sx32_wz (ds_strstart X)) by lia.
  remember (bv_swrap 32 (ds_strstart X - bv_unsigned (sx32 (wz (ds_match_start X))))) as dv eqn:Edvdef.
  clear Edvdef. apply P.Z_slow_kit.box in Edv.
  pb_store Gpend (ds_pending_buf X) 65536 (dl_Ab L) (16384 + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))
    ltac:(apply P.Z_slow_kit.tally_b0; exact (unbox _ Edv)).

  zstep. zstep. if_true.
  zstep. zstep. zs. sl.
  zstep. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  zstep.
  pb_store Gpend (arr_set (ds_pending_buf X) (16384 + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))) 65536 (dl_Ab L) (16384 + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (wrap16 (wrap32 (ds_strstart X - ds_match_start X))) 8))
    ltac:(first [apply tally_b1F | apply P.Z_slow_kit.tally_b1_mod | apply P.Z_slow_kit.tally_b1]; exact (unbox _ Edv)).

  zstep. zstep. zstep. if_true.
  zstep. zs. sl.
  zstep. zs. zstep. zstep. zs.
  gF. zstep. zstep. zstep. gX. gF. ck3. sl.
  pose proof (af_got_lib RT AF Σ _ (AM _ MU WM)) as [GOT _].
  zstep. zstep. clear GOT.
  zstep. zstep.
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  zstep. try rewrite (zb_lxor_ones 149472) by lia.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (16384 + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))) (16384 + ds_sym_next X + 1)
                    (wrap8 (Z.shiftr (wrap16 (wrap32 (ds_strstart X - ds_match_start X))) 8)))
    65536 (dl_Ab L) (16384 + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  gF. zstep.
  ck3. sl.
  match goal with MIx : mem_inv bsegs _ |- _ =>
    pose proof (u8ro_read bsegs _ Z_LENGTH_CODE (av8 length_code_a 256) (wrap8 (ds_match_length X - 3)) _ (wa (Z_LENGTH_CODE + wrap8 (ds_match_length X - 3))) (rod_length_code _ MIx)
                  (av8_nth length_code_a 256 (wrap8 (ds_match_length X - 3)) ltac:(lia)) ltac:(lia) eq_refl) as RDlc end.
  unfold Z_LENGTH_CODE in RDlc.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode.
  remember (arr_get length_code_a (wrap8 (ds_match_length X - 3))) as lcode eqn:Elcode.
  zs. clear RDlc. cbv beta. rewrite (bv8_small lcode) by lia.
  zstep. zstep. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4.
  zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. zstep. brF.
  zstep. zstep.
  replace (wz (dl_As L + 212 + (lcode + 257) * 4)) with (wz (dl_As L + 212 + 4 * lcode + 1028)) by (f_equal; lia).
  ck3. sl.
  pose proof (u16arr_read bsegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD.

  zstep. zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rlfc; lia).
  (* auipc a0; sll a5,a5,0x30 *)
  zstep. zstep.
  pose proof (tally_dd64s dv (ds_strstart X - ds_match_start X) (unbox _ Edv)) as EDD.
  replace ((ds_strstart X - ds_match_start X + -1) mod 2 ^ 16) with (tdist_D X) in EDD by (unfold tdist_D; reflexivity).
  rewrite (shl48_eqm ((dv + -1) mod 18446744073709551616) (tdist_D X) ltac:(Z.div_mod_to_equations; lia) EDD).
  assert (Rdd : 0 <= tdist_D X < 65536) by (unfold tdist_D; apply Z.mod_pos_bound; lia).
  (* srl a4,a5,0x30; add a0,a0,528 (a0 = dist_code) *)
  zstep.
  replace (Z.shiftr (tdist_D X * 281474976710656) 48) with (tdist_D X) by (rewrite Z.shiftr_div_pow2 by lia; change (2^48) with 281474976710656; rewrite Z.div_mul by lia; reflexivity).
  zstep.

  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (tdist1 X) mm j32 (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) zp1 zp2 zp3 zresv) end.
  { subst lcode. unfold tdist1. cbv zeta. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply HK. exact W2.
Qed.
End D1.
