(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_lm.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_lm.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta f48ed75e97292d8a0ec07b2ff93e9e37 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeW ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_lmatchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_lmatchA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_hash.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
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

Section LMS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINV L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma M_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma M_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma M_INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.

Definition EDL (Q : machine_state -> Prop) (mb : mem) (s' : deflate_state) : Prop :=
  forall (x11 x12 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb s' m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz 3) x11 x12 (wz (ds_prev_length s')) x14 x15
                          (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                          x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28)
                   F (wz (if 3 <=? ds_prev_length s' then SL_DEC2 else SL_LITQ)) fc None m (seg_rom asegs)).

Lemma fine_passive : forall (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch [(lo, sp); (dl_As L, dl_As L + 212)] m m' ->
  rw_cells asegs m (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) -> dout asegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) /\ dout asegs m' L rest0 c.
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros m m' c zp1 zp2 zp3 zresv MU ZS OUT ROOM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0 & Rs16 & Rs47) & (Rw0 & Rw16 & Rw47) & (Rp0 & Rp16 & Rp47) & (Rh0
    & Rh16 & Rh47) & (Rb0 & Rb16 & Rb47) & (RS0 & RS8 & RS47 & RStop)). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3. unfold apart in Q1, Q2.
  pose proof (rw_cells_bound asegs m _ _ ZS) as ZB.
  split.
  - apply (rw_cells_agree asegs m m' _ _ ZS). revert ZB. unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
    eapply agree_iv_munch; [exact MU| lia| lia| cbn [disjoint_from]; lia].
  - eapply dout_agree; [exact OUT| exact (unbox _ ROOM)|]. eapply agree_iv_munch; [exact MU| lia| lia| cbn [disjoint_from]; lia].
Qed.

Lemma slowA_lm : forall (Q : machine_state -> Prop) (mb : mem) (s : deflate_state) (hh : Z),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  0 <= ds_prev_length s <= 258 -> 0 <= ds_max_lazy_match s < 2^31 -> ds_w_size s = wsG -> 0 <= ds_strstart s <= 65536 ->
  ds_match_length s = 2 -> 0 <= hh < 65536 -> 0 <= ds_strategy s <= 4 ->
  (sl_lm_cond s hh = true -> lm_ok s hh) -> strip_inv (st_lm s hh) ->
  EDL Q mb (st_lm s hh) ->
  ELM L wsG hsG lbG flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q mb s hh.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Q mb s hh AM Rpl Rlazy WS Rss ML2 Rhh Rstrat LMOK SVF HK. unfold ELM. intros until zresv. intros W.
  unfold EDL in HK. unfold slowRA, SL_DEC2, SL_LITQ in HK.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as ((Rs0 & Rs16 & Rs47) & (Rw0 & Rw16 & Rw47) & (Rp0 & Rp16 & Rp47) & (Rh0
    & Rh16 & Rh47) & (Rb0 & Rb16 & Rb47) & (RS0 & RS8 & RS47 & RStop)). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof M_INs as INs. pose proof M_INw as INw. pose proof M_INp as INp.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EU' : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  pose proof (si_pl _ SVF) as Rplf.

  assert (C334 : forall (x8 x10 x11 x12 x14 x15 x18 x24 x28 : word) (F' : bvmap 5 word) (fc' : fcsr0) (mm : mem) (k16 k24 k32 : word) (zq1 zq2 zq3 : list byte) (zqv : word),
    WI mb (st_lm s hh) mm k16 k24 k32 (SH96 L) zq1 zq2 zq3 zqv ->
    evt asegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
                         x8 (wz (dl_As L + 172)) x10 x11 x12 (wz (ds_prev_length (st_lm s hh))) x14 x15
                         (wz (dl_As L + 176)) (wz (dl_As L + 160)) x18
                         (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                         x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
                         x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                    F' (wz 0x93418) fc' None mm (seg_rom asegs))).
  { intros until zqv. intros W'. pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM).
    unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL.
    zstep. zstep. zstep. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    - replace (3 <=? ds_prev_length (st_lm s hh)) with false in HK by (symmetry; apply Z.leb_gt; lia). eapply HK. exact W'.
    - replace (3 <=? ds_prev_length (st_lm s hh)) with true in HK by (symmetry; apply Z.leb_le; lia). eapply HK. exact W'. }

  assert (C328 : forall (x10 x11 x12 x13 x14 x15 x28 : word) (F' : bvmap 5 word) (fc' : fcsr0) (mm : mem) (k16 k24 k32 : word) (zq1 zq2 zq3 : list byte) (zqv : word),
    WI mb (st_lm s hh) mm k16 k24 k32 (SH96 L) zq1 zq2 zq3 zqv ->
    evt asegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
                         (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15
                         (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
                         (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                         (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
                         x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                    F' (wz 0x9340c) fc' None mm (seg_rom asegs))).
  { intros until zqv. intros W'. pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM).
    open_DSTAGs ST. open_A GA.
    zstep. zstep. if_false. zs. eapply C334. exact W'. }

  pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM).
  unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL.
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUF.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA.
  zstep. if_cases KH0; zify_cond KH0; rewrite ?unsigned_lit in KH0 by lia.
  -
    assert (EST : st_lm s hh = s) by (apply st_lm_false; unfold sl_lm_cond; replace (hh =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    rewrite EST in C334. eapply C334. exact W.
  - zstep. ck3. sl. zs. zstep. if_cases KLZ; zify_cond KLZ; rewrite ?unsigned_lit in KLZ by lia.
    +
      assert (EST : st_lm s hh = s).
      { apply st_lm_false. unfold sl_lm_cond. replace (ds_prev_length s <? ds_max_lazy_match s) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity. }
      rewrite EST in C328. eapply C328. exact W.
    + zstep. zstep. if_false. zstep. ck3. zs. zstep. if_false. zs. rewrite WS. zstep. rewrite bv_swrap32_id by lia. zstep. zstep.
      if_cases KD0; zify_cond KD0; rewrite ?(bv_swrap32_id (wsG + -262)) in KD0 by lia; rewrite ?unsigned_lit in KD0 by lia.
      *
        assert (EST : st_lm s hh = s).
        { apply st_lm_false. unfold sl_lm_cond. rewrite WS.
          replace (wrap32 (ds_strstart s - hh) <=? wsG - 262) with false; [rewrite andb_false_r; reflexivity|].
          symmetry. apply Z.leb_gt. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        rewrite EST in C328. eapply C328. exact W.
      * assert (CND : sl_lm_cond s hh = true).
        { unfold sl_lm_cond. rewrite WS.
          replace (hh =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (ds_prev_length s <? ds_max_lazy_match s) with true by (symmetry; apply Z.ltb_lt; lia).
          replace (wrap32 (ds_strstart s - hh) <=? wsG - 262) with true; [reflexivity|].
          symmetry. apply Z.leb_le. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        pose proof (LMOK CND) as LM.
        clear GA.
        pose proof (munch_refl [(sp + -352, sp + -328)] m) as MUf.
        zs. zs. zs. zstep. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          assert (ST1 : DSTAGs haG asegs mm L s wsG hsG lbG) by (apply (DSTAGs_agree haG asegs m mm L s ST0); eapply
            (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia) end.
        clear MUf ST0 GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
        pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
        call (longest_match_specA RT AF Σ L s hh lo (sp + -368)).
        1:{ exact ST1. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. }
        1:{ exact INs. } 1:{ exact INw. } 1:{ exact INp. }
        1:{ assumption. } 1:{ lia. } 1:{ exact LOS. } 1:{ lia. } 1:{ unfold dlay_belowAG. lia. }
        1:{ exact LM. } 1:{ exact WS. } 1:{ reflexivity. } 1:{ reflexivity. }

        assert (Rrl : 0 <= snd (longest_match s hh) <= 258) by (unfold lm_ok in LM; decompose [and] LM; lia).
        destruct (longest_match_ms s hh) as (ms & Ems).
        pose proof (st_lm_true s hh CND) as EST. cbv zeta in EST. rewrite Ems in EST, POST.
        remember (snd (longest_match s hh)) as rl eqn:Erl. clear Erl Ems.
        rewrite sl_filter_eq in EST.
        assert (Rms : 0 <= ms < 2^32) by (pose proof (si_ms _ SVF) as R0; rewrite EST in R0; destruct (_ && _) in R0; exact R0).
        clear LENS LAY0 ST1. open_DSTAGs POST. open_A GA. dsred_in GA.
        zstep. zstep. if_false. zstep.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L, dl_As L + 212)] mm) as MUf2 end.
        zs.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        remember (set_match_length (set_match_start s ms) rl) as sA eqn:EsA.
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          destruct (fine_passive m mm _ _ _ _ _ MUF (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2];
          assert (W1 : WI mb sA mm (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 172) 3)) (SH96 L) zp1 zp2 zp3 zresv) end.
        { rewrite EsA. tr_groupsAGs MUf2. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|].
          split; [exact FRL|]. split.
          - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA
              | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
              | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
          - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }

        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (C284 : (rl <=? 5) && ((ds_strategy s =? 1) || (rl =? 3) && (4096 <? wrap32 (ds_strstart s - ms))) = true ->
          forall (x10 x11 x12 x13 x14 x15 x28 : word),
          evt asegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
                         (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15
                         (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (Z.shiftr (dl_As L + 176) 3 + SHB))
                         (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                         (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
                         x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                      F (wz 0x93368) fc None mm (seg_rom asegs))) end.
        { intros CT. intros. rewrite CT in EST.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_As L, dl_As L + 212)] mm) as MUf3 end.
          clear ZS2 OUT2 W1.
          zstep. zstep. if_false. zstep. zs. zstep.
          lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
            destruct (fine_passive m mm _ _ _ _ _ MUF (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS3 OUT3] end.
          rewrite EST, EsA in C328. eapply C328.
          tr_groupsAGs MUf2. tr_groupsAGs MUf3.
          split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [exact FRL|]. split.
          - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA
              | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
              | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
          - split; [dsred; exact ZS3|]. split; [unfold dout; dsred; exact OUT3| dsred; exact ROOM]. }
        pose proof (si_strat _ SVF) as Rst0.
        zstep. if_cases KF1; zify_cond KF1; rewrite ?unsigned_lit in KF1 by lia.
        --
           replace (rl <=? 5) with false in EST by (symmetry; apply Z.leb_gt; lia). cbn [andb] in EST.
           rewrite EST in C328. eapply C328. exact W1.
        -- zstep. ck3. sl. zs. zstep. zstep. if_cases KF2; zify_cond KF2; rewrite ?unsigned_lit in KF2 by lia.
           ++
              zstep. zstep. if_cases KF3; zify_cond KF3; rewrite ?unsigned_lit in KF3 by lia.
              **
                 replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                 replace (rl =? 3) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                 cbn [andb orb] in EST. rewrite andb_false_r in EST.
                 rewrite EST in C328. eapply C328. exact W1.
              **
                 zstep. zstep. if_false. zstep. zs. zstep. if_false. zs. zstep. zstep. zstep. zstep.
                 if_cases KF4; zify_cond KF4.
                 ---
                     eapply C284. replace (rl <=? 5) with true by (symmetry; apply Z.leb_le; lia).
                     replace (rl =? 3) with true by (symmetry; apply Z.eqb_eq; lia).
                     replace (4096 <? wrap32 (ds_strstart s - ms)) with true; [rewrite orb_true_r; reflexivity|].
                     symmetry. apply Z.ltb_lt. pose proof (P.Z_slow_kit.toofar_mach (ds_strstart s) ms Rms) as TF. lia.
                 --- replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
                     replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                     replace (4096 <? wrap32 (ds_strstart s - ms)) with false in EST.
                     2:{ symmetry. apply Z.ltb_ge. pose proof (P.Z_slow_kit.toofar_mach (ds_strstart s) ms Rms) as TF. lia. }
                     rewrite andb_false_r in EST. cbn [andb orb] in EST.
                     rewrite EST in C328. eapply C328. exact W1.
           ++
              eapply C284. replace (rl <=? 5) with true by (symmetry; apply Z.leb_le; lia).
              replace (ds_strategy s =? 1) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
Qed.
End LMS.
Arguments EDL : clear implicits. Arguments EDL {ALLOC}.
