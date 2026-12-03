(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 180 of its 212 lines of code are new or changed and 415 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_hash.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_lmatchA Z_lmatchA2 Z_bkit Z_slowA_defs Z_slowA_kit.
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

Ltac gXT := rewrite xor_guard by lia; gT.
Ltac pg := match goal with |- ?g => idtac g end.

Section HS.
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
Local Notation WI := (WINV L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma H_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma H_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma H_INp : In (dl_Ap L, 65536) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma H_INh : In (dl_Ah L, 65536) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Definition SH96 : word := wz (Z.shiftr (dl_As L + 96) 3).
Definition SHML : word := wz (Z.shiftr (dl_As L + 160) 3 + SHB).

Definition ELM (Q : machine_state -> Prop) (mb : mem) (s : deflate_state) (hh : Z) : Prop :=
  forall (x5 x6 x7 x12 x13 x14 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb s m (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) SHML
       (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7
                         (wz SHB) (wz (dl_As L + 172)) (wz 2) (wz hh) x12 x13 x14 (wz (dl_As L + 160))
                         (wz (ds_prev_length s)) (wz (dl_As L + 164)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 172) 3))
                         (wz (Z.shiftr (dl_As L + 164) 3 + SHB)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3))
                         (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 128)) SH96 (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
                         (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)) (wz (dl_As L + 168)))
                    F (wz 0xa6ba8) fc None m (seg_rom bsegs)).

Lemma slowA_hash : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m j144 j152 j160 j192 (wz (Z.shiftr (dl_As L + 140) 3)) zp1 zp2 zp3 zresv ->
  strip_inv X -> 3 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_hash_size X = 32768 ->
  ELM Q mb (hash_st X) (hash_hh X) ->
  evt bsegs Q (MS (slowRA L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                      (wz (Z.shiftr (dl_As L + 144) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 96) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                      (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) x27)
                 F (wz SL_HASHQ) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV.
  intros until zresv. intros AM (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM) SV LA3 WS HS HK.
  unfold WINV, FRMA, slowRA, slowA_slots, slowA_saved, SL_HASHQ, SH96, SHML in *. cbn [app] in FRL |- *.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite HS in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof H_INs as INs. pose proof H_INw as INw. pose proof H_INp as INp. pose proof H_INh as INh.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA. open_win Gwin.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L, dl_As L + 212)] mm) as MUf end.

  zstep. zstep. sl. zstep. zs. zstep. zstep. brT.
  zstep. zstep. sl. zstep. zstep. zstep. if_true.
  zstep. zstep. zs. zs. sl. zs.
  zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
  zstep. brT. zstep. zstep. zstep. gXT. zstep. brT.
  ck3. sl.

  zstep. zstep. zstep.
  ld8 Gwin (ds_window X) 65536 (dl_Aw L) (ds_strstart X + 2) ltac:(apply Rwb; lia).
  sl. zstep. zstep. zs. sl.

  zstep. zstep. zstep.
  rewrite (P.Z_slow_model.hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia.
  pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2)) ltac:(lia)) as Rhv.
  remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) as h eqn:Eh.
  pose proof (ln_prev _ LENS) as Lprev. pose proof (ln_head _ LENS) as Lhead.
  pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_sw _ _ LAY) as Qsw. unfold apart, sh_apart in QSs, Qzs, Qsw.
  zs.

  zstep. zstep. zstep. if_true. zstep. zs. zstep. zstep. rewrite (P.Z_slow_model.shl32_shr31 h) by lia. zstep.
  zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. zstep. al2 (dl_Ah L + 2 * h). zstep. if_true.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(sp + -224, sp + -200); (sp + -176, sp + -168); (dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] mm) as MUf2 end.
  tr_groupsA MUf. pose proof (P.Z_slow_kit.box _ MUf) as BMUf0. clear MUf.
  ck3. sl.

  zstep. zstep. zstep. if_true.
  open_u16 Ghead.
  ld16 Ghead (ds_head X) 32768 (dl_Ah L) h ltac:(apply Rhb; lia).

  zstep. zstep. zstep. zs. sl. zstep. zs. zstep. zstep. zstep.
  rewrite (Z.land_comm (ds_w_mask X) (ds_strstart X)), Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  pose proof (LmatchModel.land_upper_both (ds_strstart X) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart X) (ds_w_mask X)) as pi eqn:Epi.
  zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. zstep. al2 (dl_Ap L + 2 * pi). zstep. if_true.
  ck3. sl.
  clear QSs Qzs Qsw.
  pose proof (la_Sp _ _ LAY) as QSp. pose proof (la_zp _ _ LAY) as Qzp. pose proof (la_sp _ _ LAY) as Qsp. pose proof (la_wp _ _ LAY) as Qwp. pose proof (la_ph _ _ LAY) as Qph.
  unfold apart, sh_apart in QSp, Qzp, Qsp, Qwp, Qph.
  open_u16 Gprev.
  st16 Gprev (ds_prev X) 32768 (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).

  zstep. brT. zstep. sl.
  clear QSp Qzp Qsp Qwp.
  pose proof (la_Sh _ _ LAY) as QSh. pose proof (la_zh _ _ LAY) as Qzh. pose proof (la_sh _ _ LAY) as Qsh. pose proof (la_wh _ _ LAY) as Qwh.
  unfold apart, sh_apart in QSh, Qzh, Qsh, Qwh.
  st16 Ghead (ds_head X) 32768 (dl_Ah L) h (wrap16 (ds_strstart X)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  clear QSh Qzh Qsh Qwh Qph.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Gprev3 : dprev bsegs mm L (set_prev X (arr_set (ds_prev X) pi (arr_get (ds_head X) h)))) by (unfold dprev, u16arr; dsred; exact Gprev);
    assert (Ghead3 : dhead bsegs mm L (set_head X (arr_set (ds_head X) h (wrap16 (ds_strstart X))))) by (unfold dhead, u16arr; dsred; exact Ghead);
    pose proof (munch_refl [(sp + -224, sp + -200); (sp + -176, sp + -168); (dl_As L, dl_As L + 212)] mm) as MUf3 end.
  clear Gprev Ghead.
  pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_sw _ _ LAY) as Qsw. unfold apart, sh_apart in QSs, Qzs, Qsw.
  zstep.
  zstep. zs. zstep. zstep. zs. zstep. sl. zstep. zs. zs. ck3. zs. sl. zstep. zs.
  zstep. ck3. sl. zstep. ck3. zs. sl. zstep. zs. zs.

  tr_groupsA MUf2. tr_groupsA MUf3. destruct BMUf0 as [MUf0].
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_op _ _ _ _ _ _ IO) as SEPop. pose proof (io_oh _ _ _ _ _ _ IO) as SEPoh. unfold apart in SEPos, SEPop, SEPoh.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT3 : dout bsegs mm L rest0 (ds_strm X))
      by (unfold dout in *; apply (u8arr_agree bsegs m mm _ _ OUT); rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM));
          eapply agree_iv_trans; [eapply agree_iv_munch; [exact MUf0| lia| lia| cbn [disjoint_from]; lia]|];
          eapply agree_iv_munch; [exact MUf2| lia| lia| cbn [disjoint_from]; lia]) end.
  subst h pi. unfold ELM, SH96, SHML in HK. eapply HK.
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [exact FRL|]. split.
  { unfold hash_st, RefDeflSlow2.ins_str. cbv zeta. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac; apply P.Z_slow_kit.le4_sx32_wz; lia]
      | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | unfold dwin; dsred; exact Gwin| dsred; exact Gprev3| dsred; exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY1]. }
  split; [exact ZS|]. split; [exact OUT3| exact ROOM].
Qed.
End HS.
