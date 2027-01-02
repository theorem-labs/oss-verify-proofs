(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Zp_slow_kit Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZAp_trkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_defl_iface Zp_lmatchA Zp_lmatchA2 Zp_slowA_defs Zp_slowA_kit Zp_slowA_hash Zp_slowA_lm.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.ZA_kit.shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Section LT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma T_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma T_INw : In (dl_Aw L, 2 * dl_ws L) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma T_INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Lemma fine_passiveD : forall W (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch W m m' -> disjoint_from W (dl_S L) 112 -> disjoint_from W (dl_NO L) (Z.of_nat (length rest0)) ->
  rw_cells asegs m (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) -> dout asegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haI L c zp1 zp2 zp3 zresv) /\ dout asegs m' L rest0 c.
Proof using LO SPH LAY BEL IO. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  clear LV LOW AF LOS. intros W m m' c zp1 zp2 zp3 zresv MU D1 D2 ZS OUT ROOM.
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs47) & (Rw0 & Rw16 & Rw47) & (Rp0 & Rp16 & Rp47) & (Rh0 & Rh16 & Rh47) & (Rb0 & Rb16 & Rb47) & (RS0 & RS8 & RS47 & RStop)). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (io_no _ _ _ _ _ IO) as Q3.
  pose proof (rw_cells_bound asegs m _ _ ZS) as ZB.
  assert (EZ : Z.of_nat (cells_size (zs_call_cells haI L c zp1 zp2 zp3 zresv)) = 112).
  { unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. }
  split.
  - apply (rw_cells_agree asegs m m' _ _ ZS). rewrite EZ. eapply agree_iv_munch; [exact MU| lia| lia|]. replace (dl_S L + 112 - dl_S L) with 112 by lia. exact D1.
  - eapply dout_agree; [exact OUT| exact (unbox _ ROOM)|]. eapply agree_iv_munch; [exact MU| lia| lia|].
    replace (dl_NO L + Z.of_nat (length rest0) - dl_NO L) with (Z.of_nat (length rest0)) by lia. exact D2.
Qed.

Definition litXA (X1 : deflate_state) (x7 x14 x19 x20 x21 x22 x24 x25 x27 x28 : word) : bvmap 5 word :=
  mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
      (wz (ds_sym_next X1)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (ds_sym_end X1)) (wz (Z.shiftr (dl_As L) 3)) x14 (wz (dl_As L + 5904))
      (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180)) x19 x20 x21 x22 (wz SHB) x24 x25 (wz (dl_As L + 184)) x27 x28
      (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)).

Lemma slowA_lit : forall (mb : mem) (X : deflate_state)
    (x10 x12 x13 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  strip_inv X -> 1 <= ds_strstart X -> ds_strstart X <= 2 * dl_ws L -> ds_w_size X = dl_ws L -> ds_lit_bufsize X = dl_lb L ->
  evt asegs (fun ms => exists (m' : mem) (y7 y14 : word),
      ms = MS (litXA (slit1 X) y7 y14 (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                     x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28)
              F (wz (if ds_sym_next X + 3 =? ds_sym_end X then 0x91b40 else SL_LTAIL)) fc None m' (seg_rom asegs)
      /\ WI mb (slit1 X) m' j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv)
    (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 (wz (ds_match_available X)) x12 x13 x14 x15
               (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
               x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz 0x91a08) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until zresv. intros AM W SV SS1 SS2 WS LBS. winv_intro W. unfold slowRA, litXA, SL_LTAIL, SH96 in *.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WS in *. rewrite LBS in *.
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs47) & (Rw0 & Rw16 & Rw47) & (Rp0 & Rp16 & Rp47) & (Rh0 & Rh16 & Rh47) & (Rb0 & Rb16 & Rb47) & (RS0 & RS8 & RS47 & RStop)). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof T_INs as INs. pose proof T_INw as INw. pose proof T_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Zp_slow_kit.box _ ZS) as BZS. pose proof (P.Zp_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + (dl_lb L * 4))] m) as MUf.
  open_DST ST. open_A GA. open_D GD. open_win Gwin. open_pend Gpend. open_ct Glt.
  pose proof (ln_pend _ _ LENS) as Lpend. pose proof (ln_ltf _ _ LENS) as Lltf.

  zstep. zstep. zstep. zstep. if_true.
  zstep. zstep. zs. zstep. zstep. if_false.
  zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep.
  ck3. zstep. if_false.
  ck3. zstep. if_true.
  ld8 Gwin (ds_window X) (2 * dl_ws L) (dl_Aw L) (ds_strstart X + -1) ltac:(apply Rwb; lia).
  pose proof (Rwb (ds_strstart X + -1) ltac:(lia)) as Rc.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Gwin' : dwin asegs mm L X) by exact Gwin end. clear Gwin LW.

  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb.
  unfold apart, sh_apart in Qsb, Qzb.
  ck3. zs. zstep. if_false. zs. zstep. zstep. zs.
  ck3. zstep. if_false.
  pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) ((dl_lb L) + ds_sym_next X) (wrap8 0) ltac:(reflexivity).
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  pb_store Gpend (arr_set (ds_pending_buf X) ((dl_lb L) + ds_sym_next X) (wrap8 0)) (dl_lb L * 4) (dl_Ab L) ((dl_lb L) + ds_sym_next X + 1) (wrap8 0) ltac:(reflexivity).
  zs. zs. zstep. zstep. zs. ck3. zstep. if_false.
  remember (arr_get (ds_window X) (ds_strstart X + -1)) as c eqn:Ec.
  assert (Ewc : wrap8 c = c) by (apply wrap8_id; lia).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) ((dl_lb L) + ds_sym_next X) (wrap8 0)) ((dl_lb L) + ds_sym_next X + 1) (wrap8 0))
    (dl_lb L * 4) (dl_Ab L) ((dl_lb L) + ds_sym_next X + 2) (wrap8 (wrap8 c)) ltac:(rewrite unsigned_lit by lia; rewrite !Ewc; reflexivity).

  zstep. zstep. zstep.
  replace (wz (dl_As L + 212 + c ≪ 2)) with (wz (dl_As L + 212 + 4 * c)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  ck3. zstep. if_false.
  pose proof (u16arr_read asegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * wrap8 c)
                (wz (arr_get (ds_dyn_ltree_fc X) (wrap8 c))) (wa (dl_As L + 212 + 4 * c)) Glt
                (avct_nth_fc _ _ 573 (wrap8 c) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))
    ltac:(first [apply P.Zp_slow_kit.le2_swrap16_inc_mod | apply P.Zp_slow_kit.le2_swrap16_inc | apply P.Zp_slow_kit.le2_sx16_inc]; apply Rlfc; lia).

  ck3. zs. zstep. if_false. zs. zstep. zs.

  tr_groupsA MUf.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos _ _ _ SEPob SEPoS _ _]. unfold apart in SEPos, SEPob, SEPoS.
  pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_Sb _ _ LAY) as QSb. unfold apart in QSs, QSb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveD _ m mm _ _ _ _ _ MUf ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2];
    assert (W2 : WI mb (slit1 X) mm j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv) end.
  { subst c. unfold slit1. cbv zeta. replace (ds_strstart X - 1) with (ds_strstart X + -1) by lia. rewrite LBS.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin'| exact Gprev| exact Ghead| exact Gpend| P.Zp_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with false by (symmetry; apply Z.eqb_neq; lia).
    apply evt_done. do 3 eexists. split; [| exact W2]. unfold slit1. dsred. reflexivity.
  - replace (ds_sym_next X + 3 =? ds_sym_end X) with true by (symmetry; apply Z.eqb_eq; lia).
    apply evt_done. do 3 eexists. split; [| exact W2]. unfold slit1. dsred. rewrite KB. reflexivity.
Qed.
End LT.
