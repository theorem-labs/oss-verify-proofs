(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 221 of its 259 lines of code are new or changed and 409 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_fwA_read.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_read Z_adler32.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_adler32 Z_fwA_defs Z_bkit Z_fwA_w0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Ltac join_x24 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 ?x8 (TNode TEmpty (Some _) TEmpty)) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac pg := match goal with |- ?g => idtac g end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

Definition RB_MCPY_RA : Z := 0xa4e20.
Definition RB_ADLER_RA : Z := 0xa4e90.
Definition RB_CNT : Z := 0xa4ed0.

Section RD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word).

Variables (v8 v16 v24 : word) (c72 : cell) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Hypothesis C72 : csize c72 = 8%nat.
Let S := dl_S L.

Let FRa := let s := dl_As L in
  [C8 v8; C8 v16; C8 v24; C8 (wz (s + 140)); C8 (wz (s + 144)); C8 (wz (s + 5960)); C8 (wz (s + 132)); C8 (wz (s + 176)); C8 (wz (s + 152)); c72].
Let FRb := let s := dl_As L in
  [C8 (wz 32506); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz 32768);
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Lemma FR_split : forall m, rw_cells bsegs m (sp + -288) ((fwA_slots L v8 v16 v24 c72) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) <->
  rw_cells bsegs m (sp + -288) FRa /\ rw_cells bsegs m (sp + -208) FRb.
Proof.
  intros m. unfold FRa, FRb, fwA_slots, fwA_saved. cbv zeta. cbn [app].
  lazymatch goal with |- rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?rest) <-> _ =>
    change (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: rest) with ([c0; c1; c2; c3; c4; c5; c6; c7; c8; c9] ++ rest) end.
  rewrite rw_cells_app. cbn [cells_size csize Nat.add]. rewrite C72. cbn [Nat.add].
  replace (sp + -288 + Z.of_nat 80) with (sp + -208) by lia. reflexivity.
Qed.
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf 32768 32768 X.
Hypothesis INS : ds_insert X = 0.

Lemma R_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma R_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof. apply LV. do 3 right. left. reflexivity. Qed.

Lemma fwA_r0 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31 : word) F fc (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb -> rw_cells bsegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
  zsh bsegs m S 14 -> cs_avail_in (ds_strm X) = 0 ->
  evt bsegs (fun ms => exists y12 : word,
      ms = MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 (wz S) (wz 0) y12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
              F (wz FW_HIGH) fc None m (seg_rom bsegs))
    (MS (fwR L sp gp tp (wz (dl_As L + 172)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x28 x29 x30 x31)
        F (wz FW_READ) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV C72.
  intros until zresv. intros HA ST FRa0 FRb0 ZS ZSH A0. unfold FW_READ, FW_HIGH, fwR, fwA_saved in *. subst S FRa FRb. cbv zeta in FRa0, FRb0. cbn [app] in FRb0.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof R_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  open_DST ST. open_A GA.
  zstep. zstep. sl. zstep. zs.
  gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zs. rewrite A0. zstep. if_true.
  apply evt_done. eexists. reflexivity.
Qed.

Definition rbA_saved (x23v x22v x21v x20v x19v x18v x9v x8v rav : word) : list cell :=
  [C8 x23v; C8 x22v; C8 x21v; C8 x20v; C8 x19v; C8 x18v; C8 x9v; C8 x8v; C8 rav].

Lemma rb1_cellsA : forall c p1 p2 p3 resv,
  zs_call_cells haI L (P.Z_fw_model.rb1_strm X c) p1 p2 p3 resv =
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm X) + 1))); C4 (wz (cs_avail_in (ds_strm X) - 1)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm X) + 1)));
   C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 p2;
   C8 (wz (cs_total_out (ds_strm X)));
   C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm X))); CB 4 p3; C8 (wz (P.Z_fw_read.rb1_adler X c)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, P.Z_fw_model.rb1_strm, P.Z_fw_read.rb1_adler. destruct (ds_wrap X =? 1); reflexivity.
Qed.

Definition r2post (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (w' : arr) (c : Z) (zp1 zp2 zp3 : list byte) (zresv : word) (x18 x20 x21 x22 : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      ms = MS (fwR L sp gp tp (wz FW_READ_RA) y5 y6 y7 (wz 1) y11 y12 y13 y14 y15 y16 y17 x18 x20 x21 x22 y28 y29 y30 y31)
              F (wz FW_READ_RA) fc None m' (seg_rom bsegs)
      /\ munch (fw_W L lo sp) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp + -288)
      /\ DST haI bsegs m' L (set_window X w') /\ rw_cells bsegs m' (sp + -288) FRa /\ rw_cells bsegs m' (sp + -208) FRb
      /\ rw_cells bsegs m' S (zs_call_cells haI L (P.Z_fw_model.rb1_strm X c) zp1 zp2 zp3 zresv) /\ zsh bsegs m' S 14.

Lemma rb_cnt : forall (u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u18 u20 u23 u28 u29 u30 u31 x18 x20 x21 x22 : word) F fc (m0 mA : mem) (j : list byte)
    (zp1 zp2 zp3 : list byte) (zresv : word) (w' : arr) (c : Z),
  rw_cells bsegs mA S
    [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz 0); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
     C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X)));
     C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
     C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz (P.Z_fw_read.rb1_adler X c)); C8 zresv] ->
  rw_cells bsegs mA (sp + -288) FRa -> rw_cells bsegs mA (sp + -208) FRb ->
  rw_cells bsegs mA (sp + -368) (CB 8 j :: rbA_saved (wz SHB) x22 x21 x20 (wz (dl_As L + 5932)) x18 (wz (dl_As L + 180)) (wz 3) (wz FW_READ_RA)) ->
  zsh bsegs mA S 14 -> DST haI bsegs mA L (set_window X w') ->
  munch (fw_W L lo sp) m0 mA -> wmono bsegs m0 mA -> mem_inv bsegs mA -> stk bsegs mA lo (sp + -368) -> cs_avail_in (ds_strm X) = 1 ->
  cs_next_in (ds_strm X) + 1 <= zlength inp ->
  evt bsegs (r2post F fc m0 w' c zp1 zp2 zp3 zresv x18 x20 x21 x22)
    (MS (mkR u1 (wz (sp + -368)) gp tp u5 u6 u7 (wz S) (wz 1) u10 u11 u12 u13 u14 u15 u16 u17 u18 (wz 1) u20 (wz SHB) (wz (Z.shiftr S 3 + SHB)) u23
             (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) u28 u29 u30 u31)
        F (wz RB_CNT) fc None mA (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL IO FW C72.
  intros until c. intros ZS FRa0 FRb0 FR ZSH ST MU WM MI STK A1 NX. unfold r2post, RB_CNT, FW_READ_RA, fwR, rbA_saved in *. subst S FRa FRb.
  cbv zeta in FRa0, FRb0. cbn [app] in FRb0.
  destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  (* gzio (io_in): the input facts sit under 0 < nin; here one byte is read (NX), so the input is not empty *)
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'. destruct IO' as [NI0 NO0 _ _ SEPis SEPiw _ _ _ SEPiS _ _ _ _ _ _ _ _]. unfold io_low in NI0.
  pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. pose proof (la_zw _ _ LAY) as SEP5. unfold apart, sh_apart in SEP4, SEP9, SEP5, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU288 : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  assert (EU368 : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  unfold fw_W in MU |- *.
  pose proof ST as ST0. clear ST.
  pose proof (munch_refl [(lo, sp + -288); (dl_S L, dl_S L + 112)] mA) as MUf.

  zstep. sl. zs. zstep. gF. gF. gF. zstep. sl. zs.

  zstep. ck3. sl. zs. zstep. zs.

  zstep. do 9 zstep. zstep. release_frame FR STK (sp + -288). zstep.
  first [rewrite (ret_pc_even 0x9cd58) by lia| idtac].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DST haI bsegs mm L (set_window X w'))
      by (apply (DST_agree haI bsegs mA mm L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
          pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
          pose proof (la_Ss _ _ LAY) as SEPs; pose proof (la_Sw _ _ LAY) as SEPw;
          unfold apart in SEPb, SEPp, SEPh, SEPs, SEPw; cbn [disjoint_from]; lia) end.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact ST1|]. split; [exact FRa0|]. split; [exact FRb0|]. split; [| exact ZSH].
  rewrite rb1_cellsA, A1. close_cells ZS.
Qed.

Lemma rb_w2 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 x18 y20 x21 x22 : word) F fc (m : mem) (j : list byte) (zp1 zp2 zp3 : list byte) (zresv : word) (w' : arr) (c : Z),
  ART RT Σ m -> client_consts m -> mem_inv bsegs m -> stk bsegs m lo (sp + -368) ->
  DST haI bsegs m L (set_window X w') -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb ->
  rw_cells bsegs m (sp + -368) (CB 8 j :: rbA_saved (wz SHB) x22 x21 y20 (wz (dl_As L + 5932)) x18 (wz (dl_As L + 180)) (wz 3) (wz FW_READ_RA)) ->
  rw_cells bsegs m S (zs_call_cells haI L (cset_avail_in (ds_strm X) 0) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 ->
  cs_avail_in (ds_strm X) = 1 -> cs_next_in (ds_strm X) + 1 <= zlength inp -> ds_wrap X <> 2 -> 0 <= c < 256 -> ds_strstart X + ds_lookahead X < 65536 ->
  bytes_at bsegs m (dl_Aw L + ds_strstart X + ds_lookahead X) [Z_to_bv 8 c] ->
  evt bsegs (r2post F fc m w' c zp1 zp2 zp3 zresv x18 y20 x21 x22)
    (MS (mkR x1 (wz (sp + -368)) gp tp x5 x6 x7 (wz S) (wz 1) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz 1) x20
             (wz SHB) (wz (Z.shiftr S 3 + SHB)) (wz SHB) (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) x28 x29 x30 x31)
        F (wz RB_MCPY_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FW INS C72.
  intros until c. intros HA CC MI STK ST FRa0 FRb0 FR ZS ZSH A1 NX W2 Rc DL BY. unfold RB_MCPY_RA.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti Wwr Wad1 _ _ Wpb Whb _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb' & RS). pose proof BEL as BEL'. below_openA BEL'.
  (* gzio (io_in): the input facts sit under 0 < nin; here one byte is read (NX), so the input is not empty *)
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'. destruct IO' as [NI0 NO0 _ _ SEPis SEPiw _ _ _ SEPiS _ _ _ _ _ _ _ _]. unfold io_low in NI0.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_Sw _ _ LAY) as SEP2. pose proof (la_zw _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9.
  unfold apart, sh_apart in SEP1, SEP4, SEP2, SEP5, SEP9, SEPis, SEPiw, SEPiS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof R_INs as INs. pose proof R_INw as INw.
  assert (EU368 : bv_unsigned (wz (sp + -368)) = sp + -368) by (apply unsigned_lit; lia).
  pose proof (munch_refl (fw_W L lo sp) m) as MU. pose proof (wmono_refl bsegs m) as WM.

  pose proof (shz_live RT AF Σ m (dl_Aw L) 65536 (dl_Aw L + ds_strstart X + ds_lookahead X) HA INw ltac:(lia) ltac:(reflexivity) ltac:(lia)) as SHC.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. dsred_in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. dsred_in GA.
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0.
  pose proof (munch_refl [(lo, sp + -288); (dl_S L, dl_S L + 112)] m) as MUf.
  assert (KC : forall (mA : mem) (u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u20 u23 u28 u29 u30 u31 : word),
    rw_cells bsegs mA S
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X))); C4 (wz 0); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X)));
       C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X))))); C4 (wz (cs_avail_out (ds_strm X))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X)));
       C8 (wz (msg_ptr haI (cs_msg (ds_strm X)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
       C4 (wz (cs_data_type (ds_strm X))); CB 4 zp3; C8 (wz (P.Z_fw_read.rb1_adler X c)); C8 zresv] ->
    rw_cells bsegs mA (sp + -288) FRa -> rw_cells bsegs mA (sp + -208) FRb ->
    rw_cells bsegs mA (sp + -368) (CB 8 j :: rbA_saved (wz SHB) x22 x21 y20 (wz (dl_As L + 5932)) x18 (wz (dl_As L + 180)) (wz 3) (wz FW_READ_RA)) ->
    zsh bsegs mA S 14 -> DST haI bsegs mA L (set_window X w') ->
    munch (fw_W L lo sp) m mA -> wmono bsegs m mA -> mem_inv bsegs mA -> stk bsegs mA lo (sp + -368) ->
    evt bsegs (r2post F fc m w' c zp1 zp2 zp3 zresv x18 y20 x21 x22)
      (MS (mkR u1 (wz (sp + -368)) gp tp u5 u6 u7 (wz S) (wz 1) u10 u11 u12 u13 u14 u15 u16 u17 (wz (dl_Aw L + ds_strstart X + ds_lookahead X)) (wz 1) u20 (wz SHB) (wz (Z.shiftr S 3 + SHB)) u23
               (wz (dl_As L + 120)) (wz (dl_As L + 128)) (wz (dl_As L + 112)) (wz (dl_As L + 88)) u28 u29 u30 u31)
          F (wz RB_CNT) fc None mA (seg_rom bsegs))).
  { intros. eapply rb_cnt; eassumption. }
  unfold r2post, fwR in KC |- *. unfold RB_CNT, rbA_saved, FW_READ_RA in KC, FR |- *. subst S FRa FRb. cbv zeta in FRa0, FRb0, KC. cbn [app] in FRb0, KC.
  unfold fw_W in MU, KC.

  zstep. ck3. sl. zs. gF. zstep. al8 (dl_As L). gF. zstep. ck3. sl. zs.
  zstep. zstep. brF.
  zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  -
    apply KC; [| exact FRa0| exact FRb0| exact FR| exact ZSH| exact ST0| exact MU| exact WM| exact MI| exact STK].
    unfold P.Z_fw_read.rb1_adler. replace (ds_wrap X =? 1) with false by (symmetry; apply Z.eqb_neq; exact K4). exact ZS.
  -
    zstep. ck3. sl. zs. zstep. zstep. zstep.
    eapply evt_cut.
    { apply (adler32_len1_specA (sp + -368) lo (cs_adler (ds_strm X)) (dl_Aw L + ds_strstart X + ds_lookahead X) c z8);
        [exact STK| lia| exact LOS| lia| apply Wad1; exact K4| lia| lia| exact Rc| exact BY
        | split; [cbn; tauto| cbn [cells_bytes cbytes app]; exact SHC]| left; reflexivity| exact CC| exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
    unfold RB_ADLER_RA. first [rewrite (ret_pc_even 0xa4e90) by lia| idtac].
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ _ _) => transport_after_call_fast bsegs m m1 MUa WMa end. clear MUa WMa.

    zstep. zstep. if_true. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ST2 : DST haI bsegs mm L (set_window X w'))
        by (apply (DST_agree haI bsegs m mm L _ ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..];
            pose proof (la_Sb _ _ LAY) as SEPb; pose proof (la_Sp _ _ LAY) as SEPp; pose proof (la_Sh _ _ LAY) as SEPh;
            unfold apart in SEPb, SEPp, SEPh; cbn [disjoint_from]; lia) end.
    apply KC; [| exact FRa0| exact FRb0| exact FR| exact ZSH| exact ST2| exact MU| exact WM| assumption| assumption].
    unfold P.Z_fw_read.rb1_adler. rewrite K4. cbn [Z.eqb Pos.eqb]. exact ZS.
Qed.
End RD.
