(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_slowA_dist2.v md5                                  *)
(* w5a-carry (            ): A/Z_slowA_dist2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 25c3d2de2756d87d545baf79b94a7f50 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_hash.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_dist1.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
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

Section D2.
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
Lemma E_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma E_INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.
Lemma E_INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ). Proof. apply LV. do 2 right. left. reflexivity. Qed.
Lemma E_INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ). Proof. apply LV. right. left. reflexivity. Qed.

Lemma E_ORdc : shz_or RT Σ Z_DIST_CODE 512. Proof. apply (shz_or_lits RT AF Σ _ 512 _ acc_lits_dist_code); unfold Z_DIST_CODE; lia. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMA, slowA_slots, slowA_saved in FRL; cbn [app] in FRL.

Definition insRA (T : deflate_state) (mi : Z) (v13 v14 : word) (x6 x7 x10 x11 x28 : word) : bvmap 5 word :=
  mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (ds_prev_length T - 1)) x6 x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
      x10 x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) v13 v14 (wz (ds_strstart T + 1)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz mi) (wz (dl_As L + 180))
      (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
      (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
      x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)).

Definition KINSA (Q : machine_state -> Prop) (mb : mem) (T : deflate_state) (mi : Z) (v13 v14 : word) : Prop :=
  forall (x6 x7 x10 x11 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb T m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
    evt asegs Q (MS (insRA T mi v13 v14 x6 x7 x10 x11 x28) F (wz SL_INS) fc None m (seg_rom asegs)).

Lemma slowA_tdist2 : forall (Q : machine_state -> Prop) (mb : mem) (S : deflate_state) (dd w14 : Z)
    (x10 x16 x17 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb S m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
  Z.land (w14 mod 18446744073709551616) 65535 = dd -> 0 <= dd < 32768 ->
  0 <= ds_strstart S <= 2 * wsG -> 1 <= ds_lookahead S <= 65536 -> 3 <= ds_prev_length S <= 258 -> ds_prev_length S - 1 <= ds_lookahead S ->
  3 <= ds_strstart S + ds_lookahead S <= 2 * wsG -> 0 <= ds_sym_next S < 2^18 -> 0 <= ds_sym_end S < 2^18 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc S) i < 65536) ->
  KINSA Q mb (dist2_st (sdist2 S (d_code dd))) (ds_strstart S + ds_lookahead S - 3) (wz (ds_sym_next S)) (wz (ds_sym_end S)) ->
  evt asegs Q (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
                       (wz (dl_As L + 168)) (wz (dl_As L + 172)) x10 (wz (ds_strstart S)) (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz dd) (wz w14) (wz (ds_lookahead S))
                       x16 x17 (wz (dl_As L + 180))
                       (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                       (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
                       x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                  F (wz 0x93758) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W EDD Rdd Rss Rla Rpl PLLA RSL Rsn Rse Rdfc HK. winv_intro W. unfold KINSA, insRA, SL_INS in HK.
  apply P.Z_slow_kit.box in EDD.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_ORdc as ORdc. unfold Z_DIST_CODE in ORdc.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_As L + 2504, dl_As L + 2748)] m) as MUf.
  open_DSTAGs ST. open_A GA. open_D GD. open_ct Gdt.
  pose proof (lnag_dtf _ LENS) as Ldtf.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  (* 1.4 (       ): the GOT load of _dist_code is GONE (1.3.1 auipc + ld at         /        ). At 1.4 the index goes
     to a0 (ld a0,96(sp); and a0,a4,a0) and the table to a3 (auipc a3; add a3,a3,-280 =         = Z_DIST_CODE), so the
     cut at         has a0 and a3 swapped; `add a0,a3,a0` then forms the same address. *)
  zstep. zstep.
  eapply (evt_cut asegs (fun ms' => exists y14 : word, ms' =
     MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3))
                       (wz (dl_As L + 168)) (wz (dl_As L + 172)) (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) (wz (ds_strstart S)) (wz (Z.shiftr (dl_As L + 160) 3 + SHB))
                       (wz Z_DIST_CODE) y14 (wz (ds_lookahead S))
                       x16 x17 (wz (dl_As L + 180))
                       (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                       (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
                       x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
        F (wz 0x93778) fc None m (seg_rom asegs))).
  { if_cases KDD; zify_cond KDD; rewrite ?unsigned_lit in KDD by lia.
    -
      zstep. zstep. zstep. zstep. rewrite (unbox _ EDD).
      replace (wz dd) with (wz (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) at 1 by (replace (dd <? 256) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      apply evt_done. eexists. unfold Z_DIST_CODE. reflexivity.
    - zstep. zstep. zstep. zstep. zstep. zstep.
      replace (Z.land ((dd ≫ 7 + 256) mod 18446744073709551616) 65535) with (if dd <? 256 then dd else 256 + Z.shiftr dd 7).
      2:{ replace (dd <? 256) with false by (symmetry; apply Z.ltb_ge; lia).
          change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
          rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. change (2^16) with 65536.
          Z.div_mod_to_equations. lia. }
      apply evt_done. eexists. unfold Z_DIST_CODE. reflexivity. }
  intros ms' (y14 & ->). unfold Z_DIST_CODE.
  assert (Rdci : 0 <= (if dd <? 256 then dd else 256 + Z.shiftr dd 7) < 512).
  { destruct (Z.ltb_spec dd 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. Z.div_mod_to_equations. lia. }
  assert (EDC : d_code dd = arr_get dist_code_a (if dd <? 256 then dd else 256 + Z.shiftr dd 7)) by (unfold d_code; destruct (dd <? 256); reflexivity).
  remember (if dd <? 256 then dd else 256 + Z.shiftr dd 7) as dci eqn:Edci. clear Edci.
  zstep. ck3. zstep. if_false.
  match goal with MIx : mem_inv asegs _ |- _ =>
    pose proof (u8ro_read asegs _ Z_DIST_CODE (av8 dist_code_a 512) dci _ (wa (Z_DIST_CODE + dci)) (rod_dist_code _ MIx)
                  (av8_nth dist_code_a 512 dci ltac:(lia)) ltac:(lia) eq_refl) as RDdc end.
  unfold Z_DIST_CODE in RDdc.
  pose proof (dist_code_range dci Rdci) as Rdc30.
  remember (arr_get dist_code_a dci) as dc eqn:Edc. rewrite <- EDC in Edc.
  zs. clear RDdc. cbv beta. rewrite (bv8_small dc) by lia.
  zstep. zstep. zstep.
  replace (wz (dl_As L + 2504 + dc ≪ 2)) with (wz (dl_As L + 2504 + 4 * dc)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  ck3. zstep. if_false.
  pose proof (u16arr_read asegs _ (dl_As L + 2504) (avct (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61) (2 * dc)
                (wz (arr_get (ds_dyn_dtree_fc S) dc)) (wa (dl_As L + 2504 + 4 * dc)) Gdt
                (avct_nth_fc _ _ 61 dc ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. clear RD. zstep.
  ct_store_fc Gdt (ds_dyn_dtree_fc S) (ds_dyn_dtree_dl S) 61 (dl_As L + 2504) dc (wrap16 (arr_get (ds_dyn_dtree_fc S) dc + 1))
    ltac:(first [apply P.Z_slow_kit.le2_swrap16_inc_mod | apply P.Z_slow_kit.le2_swrap16_inc | apply P.Z_slow_kit.le2_sx16_inc]; apply Rdfc; lia).

  zstep. ck3. zs. zstep. if_false. ck3. zs. zstep. if_false.
  zs. zs. zstep. zs. zs. zstep. zstep. zs. zs. zs. zstep. zs.

  tr_groupsAGs MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  subst dc.
  replace (wz (ds_strstart S + ds_lookahead S + -3)) with (wz (ds_strstart S + ds_lookahead S - 3)) by (f_equal; lia).
  replace (wz (ds_strstart S + 1)) with (wz (ds_strstart (dist2_st (sdist2 S (d_code dd))) + 1)) by reflexivity.
  replace (wz (ds_prev_length S + -3)) with (wz (ds_prev_length (dist2_st (sdist2 S (d_code dd))) - 1)) by (unfold dist2_st, sdist2; dsred; f_equal; lia).
  eapply HK.
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
  - unfold dist2_st, sdist2. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| do 5 eexists; exact GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
  - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM].
Qed.

Lemma slowA_ins : forall (n : nat) (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (mi : Z) (v13 v14 : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.ILIG wsG hsG X -> ds_prev_length X =
    Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 -> ds_strstart X + Z.of_nat n + 1 <= 2 * wsG -> 0 <= mi -> mi + 2 <
    2 * wsG ->
  (forall (x6 x7 x10 x11 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
     WI mb (deflate_slow_insert n X mi) m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv ->
     evt asegs Q (MS (insRA (deflate_slow_insert n X mi) mi v13 v14 x6 x7 x10 x11 x28) F (wz SL_INSX) fc None m (seg_rom asegs))) ->
  KINSA Q mb X mi v13 v14.
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction n as [|n IH]; intros Q mb X mi v13 v14 AM HI PLn N1 N258 SSn MI0 MI2 KEXIT; [lia|].
  unfold KINSA. intros until zresv. intros W.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_modelG.ILI_stepG wsG hsG X mi HI)
    as (HI' & ESS' & EPL').
  destruct HI as (Rss & Rih & Rhm & Rwm & Rhs & Rwb & Rhb & RHSg).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs. pose proof E_INw as INw. pose proof E_INp as INp. pose proof E_INh as INh.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).

  set (Y := if ds_strstart X + 1 <=? mi then RefDeflSlow2.ins_str (set_strstart X (ds_strstart X + 1)) (ds_strstart X + 1) else set_strstart X (ds_strstart X + 1)).
  assert (EY : set_prev_length Y (ds_prev_length X - 1) = insl_st X mi) by reflexivity.
  assert (YPL : ds_prev_length Y = ds_prev_length X) by (subst Y; destruct (_ <=? _); reflexivity).
  assert (YSTRM : ds_strm Y = ds_strm X) by (subst Y; destruct (_ <=? _); reflexivity).

  assert (FIN : forall (x6 x7 x10 x11 : word) (mm : mem) (k16 k24 k32 : word) (zq1 zq2 zq3 : list byte) (zqv : word),
    WI mb Y mm k16 k24 k32 (SH96 L) zq1 zq2 zq3 zqv ->
    evt asegs Q (MS (insRA X mi v13 v14 x6 x7 x10 x11 x28) F (wz 0x93938) fc None mm (seg_rom asegs))).
  { intros until zqv. intros W'. pose proof W' as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM). unfold FRMA, slowA_slots, slowA_saved in FRL. cbn [app] in FRL.
    unfold insRA, SL_INSX in *. unfold slow_W in MU, AM.
    pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m0 _) => pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m0) as MUf end.
    pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
    open_DSTAGs ST. open_A GA. rewrite YPL in GA.
    zstep. zstep. if_false. zs. zs. zs. zstep. zstep.
    tr_groupsAGs MUf. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (W2 : WI mb (insl_st X mi) m1 k16 k24 k32 (SH96 L) zq1 zq2 zq3 zqv) end.
    { rewrite <- EY. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; rewrite <- ?YPL; close_cells GA | exact GB| exact GC| exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
      - dsred. rewrite ?YSTRM. rewrite ?YSTRM in ZS2. rewrite ?YSTRM in OUT2. rewrite ?YSTRM in ROOM. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
    if_cases KX; zify_cond KX.
    -
      assert (N1' : (1 <= n)%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      destruct n as [|n']; [lia|].
      rewrite (ubsan_halts.W5U.U.Z_slow_model.slow_insert_more n' X mi PLn) in KEXIT.
      pose proof (IH Q mb (insl_st X mi) mi v13 v14 AM HI' ltac:(rewrite EPL', PLn; lia) ltac:(lia) ltac:(lia) ltac:(rewrite ESS'; lia) MI0 MI2 KEXIT) as IHX.
      unfold KINSA, insRA, SL_INS in IHX. rewrite ESS', EPL' in IHX. replace (ds_prev_length X - 1 - 1) with (ds_prev_length X - 1 + -1) in IHX by lia. replace (ds_strstart X + 1 + 1) with (ds_strstart X + 2) in IHX by lia. eapply IHX. exact W2.
    -
      assert (N0 : n = 0%nat) by (rewrite PLn in KX; Z.div_mod_to_equations; lia).
      subst n. rewrite (ubsan_halts.W5U.U.Z_slow_model.slow_insert_last X mi PLn) in KEXIT.
      zstep. unfold insRA, SL_INSX in KEXIT. rewrite ESS', EPL' in KEXIT. replace (ds_prev_length X - 1 - 1) with (ds_prev_length X - 1 + -1) in KEXIT by lia. replace (ds_strstart X + 1 + 1) with (ds_strstart X + 2) in KEXIT by lia. eapply KEXIT. exact W2. }

  winv_intro W. unfold insRA, SL_INS in *. unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs. zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
  -
    tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
    eapply FIN. subst Y. replace (ds_strstart X + 1 <=? mi) with false by (symmetry; apply Z.leb_gt; lia).
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
  -
    tr_groupsAGs MUs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (P.Z_slow_kit.box _ (proj1 (fine_passiveA (ALLOC := ALLOC) L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _
        _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _
        BOUT) ROOM))) as BZS1;
      pose proof (P.Z_slow_kit.box _ (proj2 (fine_passiveA (ALLOC := ALLOC) L inp rest0 lo sp SPH LAY BEL IO m m1 _ _ _
        _ _ ltac:(eapply munch_weaken; [| exact MUs]; unfold sub_fp; cbn [outside]; intros; lia) (unbox _ BZS) (unbox _
        BOUT) ROOM))) as BOUT1 end.
    clear MUs BZS BOUT.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) => pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * wsG); (dl_Ah L, dl_Ah L + 2 * hsG)] m1) as MUg end.
    open_winGs Gwin.
    zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. zs. zstep. if_false.
    zstep. zstep. zstep. zstep. if_true.
    zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. ck3.
    zstep. zs. zstep. if_false.
    zstep. zstep.
    ld8 Gwin (ds_window X) (2 * wsG) (dl_Aw L) (ds_strstart X + 3) ltac:(apply Rwb; lia).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) => assert (Gwin' : dwinGs asegs m1 L X wsG) by exact Gwin end. clear Gwin LW.
    zstep. if_false.
    zstep. zs. zstep. zstep. zstep.
    rewrite (ubsan_halts.W5U.U.Z_slow_model.hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) by
      lia.
    pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3)) ltac:(lia)) as Rhv.
    remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 3))) as h eqn:Eh.
    pose proof (lag_sp _ _ _ _ _ LAY) as Qsp. pose proof (lag_sh _ _ _ _ _ LAY) as Qsh. pose proof (lag_ph _ _ _ _ _ LAY) as Qph. pose proof (lag_zp _ _ _ _ _ LAY) as Qzp. pose proof (lag_zh _ _ _ _ _ LAY) as Qzh.
    unfold apart, sh_apart in Qsp, Qsh, Qph, Qzp, Qzh.
    open_u16Gs Ghead. open_u16Gs Gprev. pose proof (lnag_head _ LENS) as Lhead. pose proof (lnag_prev _ LENS) as Lprev.
    zstep. zs.

    zstep. zstep. zstep. if_true.
    zstep. zs. zstep. zstep. rewrite (ubsan_halts.W5U.U.Z_slow_model.shl32_shr31 h) by lia. zstep. ck3. zstep. if_false.
    zstep. zstep. zstep. if_true.
    ld16 Ghead (ds_head X) hsG (dl_Ah L) h ltac:(apply Rhb; lia).
    pose proof (Rhb h ltac:(lia)) as Rhh.

    zstep. zstep. zstep. zs. zstep. if_false.
    zstep. zs. zstep.
    zstep. rewrite Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
    pose proof (LmatchModel.land_upper_both (ds_strstart X + 1) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
    remember (Z.land (ds_strstart X + 1) (ds_w_mask X)) as pi eqn:Epi.
    zstep. ck3. zstep. if_false.
    st16 Gprev (ds_prev X) wsG (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).
    st16 Ghead (ds_head X) hsG (dl_Ah L) h (wrap16 (ds_strstart X + 1)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).

    tr_groupsAGs MUg.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (Gprev3 : dprevGs asegs mm L (set_prev X (arr_set (ds_prev X) pi (arr_get (ds_head X) h))) wsG) by (unfold dprevGs, u16arr; dsred; exact Gprev);
      assert (Ghead3 : dheadGs asegs mm L (set_head X (arr_set (ds_head X) h (wrap16 (ds_strstart X + 1)))) hsG) by (unfold dheadGs, u16arr; dsred; exact Ghead) end.
    fine_pass L inp rest0 lo sp SPH LAY BEL IO MUg BZS1 BOUT1 ROOM ZS2 OUT2.
    eapply FIN. subst Y. replace (ds_strstart X + 1 <=? mi) with true by (symmetry; apply Z.leb_le; lia).
    subst h pi. replace (ds_strstart X + 3) with (ds_strstart X + 1 + 2) in * by lia.
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    + unfold RefDeflSlow2.ins_str. cbv zeta. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | unfold dwinGs; dsred; exact Gwin'| dsred; exact Gprev3| dsred; exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0| assumption| assumption].
    + dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Lemma slowA_dexit : forall (mb : mem) (Xf : deflate_state) (mi sn se : Z)
    (x5 x6 x7 x10 x11 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Xf m j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv -> 0 <= sn < 2^32 -> 0 <= se < 2^32 ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb (exit_st Xf) m' j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv
      /\ ((sn <> se /\ ms = MS (slowRA L sp gp tp x6 x7 (wz 0) x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz sn) (wz se) (wz (ds_strstart Xf + 1))
                                          (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                                          (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28)
                            F (wz SL_HEAD) fc None m' (seg_rom asegs))
          \/ (sn = se /\ ms = MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp (wz (dl_As L + 164)) x6 x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
                                       (wz 0) x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz sn) (wz se) (wz (ds_strstart Xf + 1))
                                       (wz (dl_As L + 176)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                                       (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
                                       (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3)) x28
                                       (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900)))
                                 F (wz 0x93a34) fc None m' (seg_rom asegs))))
    (MS (mkR (wz (dl_As L + 5888)) (wz (sp + -368)) gp tp x5 x6 x7 (wz (dl_As L + 168)) (wz (dl_As L + 172))
             x10 x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB)) (wz sn) (wz se) (wz (ds_strstart Xf + 1)) (wz (Z.shiftr (dl_As L + 184) 3 + SHB)) (wz mi) (wz (dl_As L + 180))
             (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz SHB)
             (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (Z.shiftr (dl_As L + 140) 3)) (wz (dl_As L + 184)) (wz (Z.shiftr (dl_As L + 120) 3))
             x28 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz SL_INSX) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros AM W Rsn Rse. winv_intro W. unfold slowRA, SL_INSX, SL_HEAD in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUs.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. unfold sh_apart in Qzs.
  open_DSTAGs ST. open_A GA.
  ck3. zstep. zstep. if_false. zs.
  zstep. zstep. zstep. zstep. if_false. zstep. zs.
  zstep. zstep. if_false. zs.
  tr_groupsAGs MUs. fine_pass L inp rest0 lo sp SPH LAY BEL IO MUs BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (exit_st Xf) mm j16 j24 j32 (SH96 L) zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|]. split.
    - unfold exit_st. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. split; [exact ZS2|]. split; [exact OUT2| exact ROOM]. }
  zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  - apply evt_done. eexists. split; [exact W2|]. left. split; [lia| reflexivity].
  - apply evt_done. eexists. split; [exact W2|]. right. split; [lia|]. replace se with sn by lia. reflexivity.
Qed.
End D2.
Arguments insRA : clear implicits.
Arguments KINSA : clear implicits. Arguments KINSA {ALLOC}.
