(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 155 of its 193 lines of code are new or changed and 409 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_stoA_read2.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_dkit Z_fw_model Zg_fw_model Zg_sto_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit Z_trees_iface Z_defl_iface Z_defl_kitA Z_bkit Zg_defl_ifaceA Zg_readbufA Zg_stoA_kit Zg_stoA_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Z_fwA.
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
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac gU := zstep; gdecide_false.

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

Lemma st_fillw_setB : forall s n, 0 < n <= cs_avail_in (ds_strm s) -> 0 <= ds_insert s <= ds_w_size s -> ds_w_size s < 2^32 ->
  let Xr := fst (read_buf s (RB_window (ds_strstart s)) n) in
  st_fillw s n = set_insert (set_strstart Xr (ds_strstart s + n)) (ds_insert s + (if n <? ds_w_size s - ds_insert s then n else ds_w_size s - ds_insert s)).
Proof.
  intros s n Hn Hi Hw. cbv zeta. unfold st_fillw. replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite (P.Zg_fw_model.read_buf_eqn_any s (ds_strstart s) n n) by (first [unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia | lia]).
  cbn [fst]. dsred.
  pose proof (ins_add_eq (ds_insert s) n (ds_w_size s) Hi Hw ltac:(lia)) as [E _]. unfold ins_add in E. rewrite E. reflexivity.
Qed.

Section READ2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop).

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.
Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ CTX). Qed.

Local Ltac prep DI0 m' :=
  pose proof HGEOM as (LO & SPH & LOS);
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO);
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia);
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR;
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB];
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haI] in RSt;
  pose proof BEL as BEL'; below_openA BEL'; pose proof IO as IO'; io_openA IO'; unfold zlength in *;
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia);
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; unfold SHB, K_HIGH_SHADOW_hi in SR;
  pose proof (la_Ss _ _ LAY) as SEPSs; pose proof (la_zs _ _ LAY) as SEPzs; pose proof (la_zS _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS;
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity);
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bsegs m') as WM;
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM;
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS; unfold ZA_ZCALLOC, ZA_ZCFREE in ZS;
  pose proof ST as ST0.

Definition KHW2 (X4 : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x20 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_HW2 Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 x25 x26 x27 X4.

Section RD2.
Variable X3 : deflate_state.
Hypothesis HV3 : so_inv X3.
Hypothesis WS : ds_w_size X3 = 32768.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X3) < 2^31.
Variable have : Z.
Hypothesis RHV : 0 <= have.
Hypothesis RSH : ds_strstart X3 + have <= 65536.
Let n : Z := P.Z_fw_model.rb_len X3 have.
Let Xr : deflate_state := fst (read_buf X3 (RB_window (ds_strstart X3)) n).

Definition KRB2 : Prop := forall x13 x20 x22 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZB_READ_BUF Σ c Q (wz STB_RB2_RA) (wz (dl_S L)) (wz (dl_Aw L + ds_strstart X3)) (wz n) x13
     (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz n) x26 x27 X3.
Hypothesis KH0 : n = 0 -> KHW2 X3.
Hypothesis KRB : n <> 0 -> KRB2.

Lemma n_range : 0 <= n <= have /\ n <= cs_avail_in (ds_strm X3) /\ (n = 0 <-> (have = 0 \/ cs_avail_in (ds_strm X3) = 0)).
Proof. exact (P.Zg_fw_model.rb_len_range X3 have ltac:(lia) RHV). Qed.

Lemma stoB_rd2 : forall x1 x10 x11 x12 x13 x20 x22 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_RD2 Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz have) x26 x27 X3.
Proof.
  intros. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DST ST. open_A GA. clear LAY0 || idtac.
  pose proof (vi_str _ HV3) as Vstr. pose proof (vi_bs _ HV3) as Vbs. rewrite WS in Vstr. pose proof n_range as (Rn1 & Rn2 & Rn3).
  unfold STB_RD2.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zs.

  assert (J : forall y11 y12 : word,
    evt bsegs Q (MS (mkR x1 (wz (bv_unsigned (r_sp r) + -240)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_S L)) y11 y12 x13 y14 y15 y16 y17
                      (wz (gsh (dl_As L))) (wz (gsh (dl_As L + 5952))) (wz (gsh (dl_As L + 152))) x27 (wz (dl_As L + 5952)) x22 (wz SHB) (wz n) x26 x20 y28 y29 y30 y31)
                F (wz 0xa2c10) fc None m' (seg_rom bsegs))).
  { intros y11 y12.
    (* 1.4: `ld a2,72(sp)` (s + 96) is hoisted above `beqz s9`, and the bltu above joins at it *)
    zs. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    {   unfold KHW2, KG in KH0. eapply (KH0 ltac:(lia)). exact DI0. }

    ck3. sl. zs. zstep. zs. sl. zs. zs.
    zstep. replace (ds_strstart X3 + dl_Aw L) with (dl_Aw L + ds_strstart X3) by lia.
    gF. zstep. zstep. zstep. gU. zstep. zstep.
    unfold KRB2, KG in KRB. eapply (KRB ltac:(lia)). exact DI0. }
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    replace (wz have) with (wz n) by (f_equal; unfold n, P.Z_fw_model.rb_len; destruct (Z.ltb_spec have (cs_avail_in (ds_strm X3))); lia).
    apply J.
  -
    zstep. replace (wz (cs_avail_in (ds_strm X3))) with (wz n) by (f_equal; unfold n, P.Z_fw_model.rb_len; destruct (Z.ltb_spec have (cs_avail_in (ds_strm X3))); lia).
    apply J.
Qed.

Hypothesis KH1 : n <> 0 -> KHW2 (st_fillw X3 n).

Lemma stoB_rd2b : forall x1 x10 x11 x12 x13 x20 x22 x26 x27, n <> 0 ->
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_RB2_RA Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 (wz n) x26 x27 Xr.
Proof.
  intros until x27. intros NZ. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (vi_str _ HV3) as Vstr. pose proof (vi_bs _ HV3) as Vbs. pose proof (vi_ins _ HV3) as Vins. rewrite WS in Vstr, Vins. pose proof n_range as (Rn1 & Rn2 & Rn3).
  pose proof (P.Z_fw_model.read_buf_small X3 (ds_strstart X3) n) as RBS. cbv zeta in RBS. fold Xr in RBS.
  replace (P.Z_fw_model.rb_len X3 n) with n in RBS by (unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X3))); lia).
  destruct RBS as (_ & EAI & ELA & ESS & EIN & EHW & EWSZ).
  assert (EWS : ds_w_size Xr = 32768) by (rewrite <- WS; unfold Xr, read_buf; destruct (_ =? 0); [reflexivity|]; dsred; destruct (ds_wrap X3 =? 1); [| destruct (ds_wrap X3 =? 2)]; reflexivity).
  rewrite ESS, EIN, EWS in *.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_RB2_RA. unfold KHW2, KG in KH1.

  set (iv := ds_insert X3 + (if n <? 32768 - ds_insert X3 then n else 32768 - ds_insert X3)).
  assert (EF : st_fillw X3 n = set_insert (set_strstart Xr (ds_strstart X3 + n)) iv).
  { subst iv. rewrite <- WS. apply (st_fillw_setB X3 n); [lia| rewrite WS; lia| rewrite WS; lia]. }
  assert (LEAF : forall (mB : mem) (F0 : bvmap 5 word) (fc0 : fcsr0) y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y25 y26 y27 y28 y29 y30 y31,
    rw_cells bsegs mB (dl_As L) (dsA_cells L (set_insert (set_strstart Xr (ds_strstart X3 + n)) iv) hA1 hA2 hA3 hA4 hA5) ->
    rw_cells bsegs mB (dl_As L + 5881) (dsD_cells L (set_insert (set_strstart Xr (ds_strstart X3 + n)) iv) hD0 hD1 hD2 hD3 hD4) ->
    munch (deflA_W L rest0 lo r) m' mB -> munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m' mB -> wmono bsegs m' mB -> wmono bsegs me mB -> mem_inv bsegs mB ->
    stk bsegs mB lo (bv_unsigned (r_sp r) + -240) -> zsh bsegs mB (dl_S L) 14 ->
    rw_cells bsegs mB (dl_S L) (zs_call_cells haI L (ds_strm Xr) zp1 zp2 zp3 zresv) ->
    rw_cells bsegs mB (bv_unsigned (r_sp r) + -240) (stoB_spills L flush ai0 j0 ++ deflA_saved r) ->
    evt bsegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -240)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_As L + 152)) y10 y11 y12 y13 y14 y15 y16 y17
                      (wz (gsh (dl_As L))) (wz (gsh (dl_As L + 5952))) (wz (gsh (dl_As L + 152))) y27 (wz (dl_As L + 5952)) y22 (wz SHB) y25 y26 y20 y28 y29 y30 y31)
                F0 (wz STB_HW2) fc0 None mB (seg_rom bsegs))).
  { intros mB F0 fc0. do 21 intro. intros GA' GD' MUw MU' WM' WMt MI' STK' ZSH' ZS' FR'. eapply (KH1 NZ). rewrite EF.
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mB _ ENV0 PR ZSM MUw WM' WMt MI' STK' ZSH'); [| | | exact FR'].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS'|].
      clear - ST0 GA' GD' MU' LAY. destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsA MU'.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD'| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY].
    - pose proof (unbox _ BOUT) as DOUT. clear - DOUT ROOM MU' IO LO SPH. pose proof (io_os _ _ _ _ _ _ IO) as S1. pose proof (io_no _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold dout in DOUT |- *. dsred. apply (dout_agree bsegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MU'); [lia| lia| cbn [disjoint_from]; lia].
    - dsred. exact ROOM. }

  zs. zstep. sl. zs. zstep. zs.

  zs. zstep. sl. zs. zstep. ck3. zs. zs. sl. zs. zs.

  zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  -
    zstep. sl. zstep. zs. name_mem mB.
    apply (LEAF mB); first [assumption | exact MU
        | (subst iv; replace (n <? 32768 - ds_insert X3) with true by (symmetry; apply Z.ltb_lt; lia);
           first [unfold dsA_cells; dsred; rewrite ?EWSZ, ?EHW, ?ELA; close_cells GA | unfold dsD_cells; dsred; close_cells GD])].
  -
    zstep. zstep. sl. zstep. zs. name_mem mB.
    apply (LEAF mB); first [assumption | exact MU
        | (subst iv; replace (n <? 32768 - ds_insert X3) with false by (symmetry; apply Z.ltb_ge; lia);
           first [unfold dsA_cells; dsred; rewrite ?EWSZ, ?EHW, ?ELA; close_cells GA | unfold dsD_cells; dsred; close_cells GD])].
Qed.
End RD2.
End READ2.
