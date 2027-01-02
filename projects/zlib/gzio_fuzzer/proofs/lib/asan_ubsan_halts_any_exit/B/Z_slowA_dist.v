(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 114 of its 146 lines of code are new or changed and 415 lines of the source are left out. *)
(* B 1.4: the composition of the dist path
   (Z_slowA_dist1 / Z_slowA_dist2 1.4) at the 1.4 states: SL_DIST as both decide paths leave it, the exit to SL_HEAD /
   SL_FBA with s3 / s4 / s6 / s7 = s + 144 / 120 / 112 / 88 >> 3, s5 = hash's SH96, s8 = shadow (s + 184),
   s10 = s + 128 >> 3, s11 = shadow (s + 172); the junk words those Z_slowA_hash 1.4's ELM leaves (s + 120 / 128 / 144
   >> 3, SHML, s + 140 >> 3).  The Require of Z_slowA_kit2 is dropped (no name of it is cited). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_lmatchA Z_lmatchA2 Z_bkit Z_slowA_defs Z_slowA_kit Z_slowA_pass Z_slowA_hash Z_slowA_dist1 Z_slowA_dist2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Ltac pg := match goal with |- ?g => idtac g end.

Section D3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Definition dist_postA (mb : mem) (X : deflate_state) : machine_state -> Prop :=
  fun ms => exists (F : bvmap 5 word) (fc : fcsr0) (m' : mem) (x5 x6 x7 x10 x13 x14 x15 x16 x17 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb (fst (st_sdist X)) m' (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv
    /\ ((snd (st_sdist X) = false
         /\ ms = MS (slowRA L sp gp tp x5 x6 x7 x10 (wz 2) (wz (ds_strstart (fst (st_sdist X)))) x13 x14 x15 x16 x17
                         (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3))
                         (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3))
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)))
                    F (wz SL_HEAD) fc None m' (seg_rom bsegs))
        \/ (snd (st_sdist X) = true
         /\ ms = MS (slowRA L sp gp tp x5 x6 x7 x10 (wz 2) (wz (ds_strstart (fst (st_sdist X)))) x13 x14 x15 x16 x17
                         (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) SH96 (wz (Z.shiftr (dl_As L + 112) 3))
                         (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (Z.shiftr (dl_As L + 128) 3))
                         (wz (Z.shiftr (dl_As L + 172) 3 + SHB)))
                    F (wz SL_FBA) fc None m' (seg_rom bsegs))).

(** B 1.4: the state at SL_DIST is the one both decide paths leave (Z_slowA_dist1's slowA_tdist1) *)
Lemma slowA_dist : forall (mb : mem) (X : deflate_state)
    (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  strip_inv X -> dist_cond X = true -> sdist_ok 32768 X -> 1 <= ds_lookahead X <= 65536 ->
  ds_w_size X = 32768 -> ds_hash_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  evt bsegs (dist_postA mb X)
    (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (dl_As L + 160)) x16 x17 x19
               (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
               (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) SH96 x27) F (wz SL_DIST) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W SV DC (PLLA & SL3 & DD & _ & _) RLA WS HS LBS.
  unfold dist_cond in DC. apply andb_prop in DC. destruct DC as [DC1 _]. apply Z.leb_le in DC1.
  pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite HS in *. rewrite LBS in *.
  destruct (sdist_eq X DC1 PLLA ltac:(lia) SL3 ltac:(lia)) as [EF ES].
  eapply (slowA_tdist1 RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW _ mb X);
    [exact AM| exact W| exact SV| exact DC1| exact RLA| exact WS| exact LBS|].
  unfold KT1A. intros until zresv0. intros W1.
  eapply (slowA_tdist2 RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW _ mb (sdist1 X) (sdist_D X));
    [exact AM| exact W1| | | | | | | | | | ].
  1:{ unfold sdist_D in *. pose proof (Z.mod_pos_bound (ds_strstart X - ds_prev_match X + -2) (2^16) ltac:(lia)). lia. }
  1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. }
  1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. } 1:{ unfold sdist1. dsred. lia. }
  1:{ intros i Hi. unfold sdist1. dsred. apply Rdfc. exact Hi. }
  remember (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) as T eqn:ET.
  assert (TSS : ds_strstart T = ds_strstart X) by (rewrite ET; unfold dist2_st, sdist2, sdist1; dsred; reflexivity).
  assert (TPL : ds_prev_length T = ds_prev_length X - 2) by (rewrite ET; unfold dist2_st, sdist2, sdist1; dsred; reflexivity).
  assert (TI : P.Z_slow_model.ILI T).
  { rewrite ET. unfold P.Z_slow_model.ILI, dist2_st, sdist2, sdist1. dsred.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros j Hj; apply Rwb; lia | intros j Hj; apply Rhb; lia]. }
  replace (ds_strstart (sdist1 X) + ds_lookahead (sdist1 X) - 3) with (ds_strstart X + ds_lookahead X - 3) by (unfold sdist1; dsred; reflexivity).
  eapply (slowA_ins RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW (Z.to_nat (ds_prev_length X - 2)) _ mb T (ds_strstart X + ds_lookahead X - 3));
    [exact AM| exact TI| rewrite TPL; lia| lia| lia| rewrite TSS; lia| lia| lia|].
  intros until zresv1. intros WF.
  eapply evt_mono.
  { eapply (slowA_dexit RT AF Σ L flush inp rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LO LOS SPH LAY BEL IO LV LOW mb _ (ds_strstart X + ds_lookahead X - 3) (ds_sym_next (sdist1 X)) (ds_sym_end (sdist1 X)));
      [exact AM| exact WF| unfold sdist1; dsred; lia| unfold sdist1; dsred; lia]. }
  intros ms (m' & y10 & y15 & W' & ->); unfold dist_postA; rewrite EF, ES.
  destruct (Z.eqb_spec (ds_sym_next (sdist1 X)) (ds_sym_end (sdist1 X))) as [EQ|NE].
  - do 16 eexists. split; [exact W'|]. right. split; [apply Z.eqb_eq; unfold sdist1 in EQ; dsred in EQ; exact EQ|].
    unfold exit_st, SL_FBA. dsred. reflexivity.
  - do 16 eexists. split; [exact W'|]. left. split; [apply Z.eqb_neq; unfold sdist1 in NE; dsred in NE; exact NE|].
    unfold exit_st. dsred. reflexivity.
Qed.
End D3.
