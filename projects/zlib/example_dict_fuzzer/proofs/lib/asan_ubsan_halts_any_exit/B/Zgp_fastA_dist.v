(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_slow_kit Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Zgp_fast_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZAp_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_bkit Zp_defl_iface Zp_slowA_defs Zp_slowA_pass Zgp_defl_iface2A Zgp_fastA_defs Zgp_fastA_kit Zgp_fastA_hash Zgp_fastA_dist1 Zgp_fastA_dist2 Zgp_fastA_ins.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

Section D3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVF L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).

Local Notation EHF' := (EHF L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Local Notation KDEC' := (KDEC L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).

Lemma fastA_insbr : forall (Q : machine_state -> Prop) (mb : mem) (T : deflate_state) (sn se : Z),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  ILIF (dl_ws L) (dl_hs L) T -> 3 <= ds_match_length T <= 258 -> ds_strstart T + ds_match_length T + 2 <= 2 * dl_ws L -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  (sn <> se -> EHF' Q mb FA_HEAD (st_ins T) (wz sn)) ->
  (sn = se -> EHF' Q mb FA_FBA (st_ins T) (wz sn)) ->
  KDEC' Q mb FA_INS T sn se.
Proof using AF LO LOS SPH LAY BEL IO LV LOW. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros Q mb T sn se AM TI Rml SS2 Rsn Rse KH0 KA0.
  pose proof TI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb).
  rewrite st_ins_eq in KH0, KA0. cbv zeta in KH0, KA0.
  apply (fastA_ins0 RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW _ mb T);
    [exact AM| exact TI| lia| lia|].
  set (Y0 := set_match_length T (ds_match_length T - 1)) in *.
  assert (YI : ILIF (dl_ws L) (dl_hs L) Y0) by (unfold ILIF, Y0; dsred; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [lia|]; split; [exact Rwb| exact Rhb]).
  assert (YML : ds_match_length Y0 = Z.of_nat (Z.to_nat (ds_match_length T - 1))) by (unfold Y0; dsred; rewrite Z2Nat.id; lia).
  assert (N1 : (1 <= Z.to_nat (ds_match_length T - 1))%nat) by lia.
  apply (fastA_insl RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW (Z.to_nat (ds_match_length T - 1)) _ mb Y0 (ds_hash_shift T) _ _ AM YI ltac:(reflexivity) YML N1);
    [rewrite Z2Nat.id by lia; lia| rewrite Z2Nat.id by lia; unfold Y0; dsred; lia|].
  destruct (fast_insert_strstart _ Y0 YML N1) as [EYS _]. rewrite Z2Nat.id in EYS by lia.
  apply (fastA_iexit RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW _ mb);
    [exact AM| rewrite EYS; unfold Y0; dsred; lia| lia| lia| exact KH0| exact KA0].
Qed.

Definition dist_postA (mb : mem) (X : deflate_state) : machine_state -> Prop :=
  fun ms => exists (F : bvmap 5 word) (fc : bv 32) (m' : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb (fst (st_dist X)) m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv
    /\ ms = MS (fastRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31)
               F (wz (if snd (st_dist X) then FA_FBA else FA_HEAD)) fc None m' (seg_rom bsegs).

Lemma fastA_dist : forall (mb : mem) (X : deflate_state)
    (x1 x5 x6 x11 x12 x13 x14 x15 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv ->
  trip_inv X -> 3 <= ds_match_length X -> dist_ok X -> 1 <= ds_lookahead X <= 2 * dl_ws L ->
  ds_w_size X = dl_ws L -> ds_hash_size X = dl_hs L -> ds_lit_bufsize X = dl_lb L ->
  evt bsegs (dist_postA mb X)
    (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_match_length X)) x11 x12 x13 x14 x15 (wz (dl_As L + 5888)) x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
        F (wz FA_DIST) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros AM W SV ML3 (MLLA & DD & SS2) RLA WS HS LBS.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite HS in *. rewrite LBS in *.
  destruct (tally_dist_eq X) as [EF ES].
  eapply (fastA_tdist1 RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW _ mb X);
    [exact AM| exact W| exact SV| exact ML3| exact RLA| exact WS| exact LBS|].
  unfold KT1B. intros until zresv0. intros W1.
  assert (RD : 0 <= tdist_D X < 32768).
  { unfold tdist_D in *. pose proof (Z.mod_pos_bound (ds_strstart X - ds_match_start X + -1) (2^16) ltac:(lia)). lia. }
  set (T := tdist2 (tdist1 X) (d_code (tdist_D X))) in *.
  assert (TI : ILIF (dl_ws L) (dl_hs L) T).
  { unfold ILIF, T, tdist2, tdist1. cbv zeta. dsred.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros j Hj; apply Rwb; lia | intros j Hj; apply Rhb; lia]. }
  assert (ESN : ds_sym_next (tdist1 X) = ds_sym_next X + 3) by reflexivity.
  assert (ESE : ds_sym_end (tdist1 X) = ds_sym_end X) by reflexivity.

  assert (KEND : forall T' j32', fst (st_dist X) = T' ->
     (ds_sym_next X + 3 <> ds_sym_end X -> EHF' (dist_postA mb X) mb FA_HEAD T' j32')
     /\ (ds_sym_next X + 3 = ds_sym_end X -> EHF' (dist_postA mb X) mb FA_FBA T' j32')).
  { intros T' j32' ET'. split; intros C; unfold EHF; intros; apply evt_done; unfold dist_postA; rewrite ES, ET'; do 28 eexists; (split; [eassumption|]).
    - replace (ds_sym_next X + 3 =? ds_sym_end X) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - replace (ds_sym_next X + 3 =? ds_sym_end X) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
  eapply (fastA_tdist2 RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW _ mb (tdist1 X) (tdist_D X));
    [exact AM| exact W1| exact RD| | | | | | | | | ].
  1:{ unfold tdist1. cbv zeta. dsred. lia. } 1:{ unfold tdist1. cbv zeta. dsred. lia. } 1:{ unfold tdist1. cbv zeta. dsred. lia. }
  1:{ unfold tdist1. cbv zeta. dsred. lia. } 1:{ rewrite ESN. lia. } 1:{ rewrite ESE. lia. }
  1:{ intros i Hi. unfold tdist1. cbv zeta. dsred. apply Rdfc. exact Hi. }
  -
    fold T. intros IC. rewrite ESN, ESE.
    assert (EF' : fst (st_dist X) = st_ins T) by (rewrite EF; cbv zeta; fold T; rewrite IC; reflexivity).
    destruct (KEND _ (wz (ds_sym_next X + 3)) EF') as [KH0 KA0].
    apply (fastA_insbr _ mb T); [exact AM| exact TI| unfold T, tdist2, tdist1; cbv zeta; dsred; lia| unfold T, tdist2, tdist1; cbv zeta; dsred; lia| lia| lia| exact KH0| exact KA0].
  -
    fold T. intros IC. rewrite ESN, ESE.
    assert (EF' : fst (st_dist X) = noins_st T) by (rewrite EF; cbv zeta; fold T; rewrite IC; apply noins_eq).
    apply (fastA_noins RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 LO LOS SPH LAY BEL IO LV LOW _ mb T);
      [exact AM| exact TI| unfold T, tdist2, tdist1; cbv zeta; dsred; lia| unfold T, tdist2, tdist1; cbv zeta; dsred; lia| lia| lia
      | intros C j32'; exact (proj1 (KEND _ j32' EF') C)| intros C j32'; exact (proj2 (KEND _ j32' EF') C)].
Qed.
End D3.
