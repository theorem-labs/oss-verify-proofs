(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_misc.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_misc.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 35edd5d6ab21fbe7751d9db493b2bcaf *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_lm.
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

Section MS.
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
Lemma S_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fine_passiveA : forall (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch [(lo, sp); (dl_As L, dl_As L + 212)] m m' ->
  rw_cells asegs m (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) -> dout asegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) /\ dout asegs m' L rest0 c.
Proof using LO SPH LAY BEL IO.
  clear LV LOW AF LOS. intros m m' c zp1 zp2 zp3 zresv MU ZS OUT ROOM.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_Ss _ _ _ _ _ LAY) as Q1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as Q2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as Q3. unfold apart in Q1, Q2.
  pose proof (rw_cells_bound asegs m _ _ ZS) as ZB.
  split.
  - apply (rw_cells_agree asegs m m' _ _ ZS). revert ZB. unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
    eapply agree_iv_munch; [exact MU| lia| lia| cbn [disjoint_from]; lia].
  - eapply dout_agree; [exact OUT| exact (unbox _ ROOM)|]. eapply agree_iv_munch; [exact MU| lia| lia| cbn [disjoint_from]; lia].
Qed.

Lemma fine_passiveW : forall W (m m' : mem) (c : cstrm) (zp1 zp2 zp3 : list byte) (zresv : word),
  munch W m m' -> sub_fp W [(lo, sp); (dl_As L, dl_As L + 212)] ->
  rw_cells asegs m (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) -> dout asegs m L rest0 c ->
  Box (length (cs_out_rev c) <= length rest0)%nat ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haG L c zp1 zp2 zp3 zresv) /\ dout asegs m' L rest0 c.
Proof using LO SPH LAY BEL IO.
  clear LV LOW AF LOS. intros W m m' c zp1 zp2 zp3 zresv MU SUB ZS OUT ROOM.
  apply (fine_passiveA m m'); [| exact ZS| exact OUT| exact ROOM]. eapply munch_weaken; [exact SUB| exact MU].
Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Lemma slowA_dec2 : forall (mb : mem) (X : deflate_state)
    (x10 x11 x12 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  0 <= ds_match_length X <= 258 -> 0 <= ds_prev_length X <= 258 ->
  evt asegs (eq (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz (ds_match_length X)) x11
                          (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz (ds_prev_length X)) x14 x15
                          (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                          x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28)
                   F (wz (if ds_match_length X <=? ds_prev_length X then SL_DIST else SL_LITQ)) fc None m (seg_rom asegs)))
    (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 x12 (wz (ds_prev_length X)) x14 x15
               (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
               x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_DEC2) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rml Rpl. winv_intro W. unfold slowRA, SL_DEC2, SL_DIST, SL_LITQ in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - replace (ds_match_length X <=? ds_prev_length X) with true by (symmetry; apply Z.leb_le; lia). apply evt_done. reflexivity.
  - replace (ds_match_length X <=? ds_prev_length X) with false by (symmetry; apply Z.leb_gt; lia). apply evt_done. reflexivity.
Qed.

Lemma slowA_litq : forall (mb : mem) (X : deflate_state)
    (x10 x11 x12 x13 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  0 <= ds_match_available X <= 1 ->
  evt asegs (eq (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 168) 3 + SHB))
                          (wz (ds_match_available X)) x12 x13 x14 x15
                          (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                          x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28)
                   F (wz (if ds_match_available X =? 0 then SL_AVAIL else 0x93454)) fc None m (seg_rom asegs)))
    (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 x12 x13 x14 x15
               (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
               x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_LITQ) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rma. winv_intro W. unfold slowRA, SL_LITQ, SL_AVAIL in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. zstep. if_false. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - replace (ds_match_available X =? 0) with true by (symmetry; apply Z.eqb_eq; lia). apply evt_done. rewrite KB. reflexivity.
  - replace (ds_match_available X =? 0) with false by (symmetry; apply Z.eqb_neq; lia). apply evt_done. reflexivity.
Qed.

Lemma slowA_avail : forall (mb : mem) (X : deflate_state)
    (x11 x12 x13 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_lookahead X < 2^31 ->
  evt asegs (fun ms => exists (m' : mem) (y10 : word),
      ms = MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) y10 (wz 0) x12 x13 x14 x15
                      (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                      x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_HEAD) fc None m' (seg_rom asegs)
      /\ WI mb (avail0_st X) m' j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv)
    (MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 168) 3 + SHB)) (wz 0) x12 x13 x14 x15
               (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
               x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_AVAIL) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rss Rla. winv_intro W. unfold slowRA, SL_AVAIL, SL_HEAD in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zstep. zs.
  zstep. zstep. zstep. if_false. zs. zstep. zs.
  zstep. zstep. zstep. if_false. zs. zstep. zs. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveW _ m mm _ _ _ _ _ MUf ltac:(unfold sub_fp; cbn [outside inside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2] end.
  tr_groupsAGs MUf.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - unfold avail0_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
  - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM].
Qed.

(* 1.4 (       ): s1 = s + 172 on entry (KLT); 1.3.1 reloaded it with `ld s1,144(sp)` at        , now GONE *)
Lemma slowA_ltail : forall (mb : mem) (Y : deflate_state)
    (x7 x8 x10 x11 x12 x13 x14 x15 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv ->
  0 <= ds_strstart Y < 2^31 -> 0 <= ds_lookahead Y < 2^31 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  evt asegs (fun ms => exists (m' : mem) (y11 : word),
      WI mb (ltail_st Y) m' j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv
      /\ ((cs_avail_out (ds_strm Y) = 0
           /\ ms = MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
                            (wz 0) y11 x12 x13 x14 x15 (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180)) x19 x20 x21 x22 (wz SHB) x24 x25 (wz (dl_As L + 184)) x27 x28
                            (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz SL_EPI) fc None m' (seg_rom asegs))
          \/ (cs_avail_out (ds_strm Y) <> 0
           /\ ms = MS (slowRA L sp gp tp (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 (wz (cs_avail_out (ds_strm Y))) y11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28)
                       F (wz SL_HEAD) fc None m' (seg_rom asegs))))
    (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 x8 (wz (dl_As L + 172))
             x10 x11 x12 x13 x14 x15 (wz (dl_As L + 176)) (wz (dl_As L + 160)) x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28
             (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz SL_LTAIL) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rss Rla Rao. winv_intro W. unfold slowRA, SL_LTAIL, SL_HEAD, SL_EPI in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof S_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. unfold apart in QSs.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. zstep. zs.
  zstep. zstep. zstep. zstep. if_false. zs. zstep. zstep. zstep. zstep. zstep. if_true.
  zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveW _ m mm _ _ _ _ _ MUf ltac:(unfold sub_fp; cbn [outside inside]; intros; lia) (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2] end.
  tr_groupsAGs MUf.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  assert (W2 : WI mb (ltail_st Y) mm j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - unfold ltail_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - apply evt_done. do 2 eexists. split; [exact W2|]. right. split; [lia| reflexivity].
  - zstep. apply evt_done. do 2 eexists. split; [exact W2|]. left. split; [lia|]. rewrite KB. reflexivity.
Qed.
End MS.
