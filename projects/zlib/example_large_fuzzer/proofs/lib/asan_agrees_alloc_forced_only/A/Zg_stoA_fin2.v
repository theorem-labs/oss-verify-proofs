(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS RefDeflStored9 BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface ZA_trkit ZA_tremit Z_slowA_pass Z_fwA Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit.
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
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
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
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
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
Section FN2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVS L flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma N2_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma N2_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

(* ASan 1.4: the stored tail's join 0x8cdf0. 1.4 adds `if (last) { s->bi_used = 8; return finish_started; }`
   (1.3.1 returned `last * 2` directly): beqz s6 (last) -> 0x8ce1c (li a0,0) -> EPI; else li a0,2; ld s9,208(sp); add a1,s10,16
   (s + 5944, bi_used = the D group's junk word h3); its shadow check; li a2,8; sw a2,0(a1); j EPI. The state is unchanged. *)
Definition STA_JOIN : Z := 0x8ce40.
Lemma stoA_lastB : forall (mb : mem) (Y : deflate_state) (last : Z) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb Y m j168 j192 j200 zp1 zp2 zp3 zresv -> 0 <= last <= 1 ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb Y m' j168 j192 j200 zp1 zp2 zp3 zresv
      /\ exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
           ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz (last * 2)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                   F (wz STA_EPI) fc None m' (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz last) x23 x24 x25 (wz (dl_As L + 5928)) x27 x28 x29 x30 x31)
        F (wz STA_JOIN) fc None m (seg_rom asegs)).
Proof.
  intros until zresv. intros AM W RL. pose proof W as W0. winv_intro W. unfold STA_JOIN, STA_EPI in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N2_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  { (* last = 0: 0x8ce1c li a0,0 *)
    zstep. replace (wz 0) with (wz (last * 2)) by (f_equal; lia).
    apply evt_done. exists m. split; [exact W0| do 27 eexists; reflexivity]. }
  clear W0. open_DST ST. open_A GA. open_D GD.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf1.
  (* li a0,2; ld s9,208(sp); add a1,s10,16; srl; add; lb; bnez; li a2,8; sw a2,0(a1); j EPI *)
  zstep. zstep. zstep. zstep. zstep. zstep. sl. zstep. zstep. zstep.
  replace (wz 2) with (wz (last * 2)) by (f_equal; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveD L inp rest0 lo sp SPH LAY BEL IO _ m mm _ _ _ _ _ MUf1
                ltac:(pose proof (la_Ss _ _ LAY) as Q1; unfold apart in Q1; cbn [disjoint_from]; lia)
                ltac:(pose proof (io_no _ _ _ _ _ IO) as Q3; pose proof (io_os _ _ _ _ _ IO) as Q2; unfold apart in Q2; cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS2 OUT2]
  end.
  tr_groupsA MUf1.
  apply evt_done. eexists. split; [| do 27 eexists; reflexivity].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [unfold FRMS, stoA_slots, stoA_saved; cbn [app]; exact FRL|].
  split.
  { constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC
                 | exists hD0, hD1, hD2; eexists; exists hD4; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                 | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY0]. }
  split; [exact ZS2|]. split; [exact OUT2| exact ROOM].
Qed.

Variables (mb : mem) (X1 : deflate_state) (len last : Z).
Let X2 := set_block_start X1 (ds_block_start X1 + len).
Let X3 := tr_flush_bits X2.
Hypothesis RLEN : 0 <= len <= 65535.
Hypothesis RBS1 : 0 <= ds_block_start X1 /\ ds_block_start X1 + len <= 65536.
Hypothesis RL : 0 <= last <= 1.
Hypothesis BI2 : BINV 65536 X2.
Hypothesis RPB3 : ds_pending X3 <= 65536.
Hypothesis RP3 : 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31.
Hypothesis RPO3 : 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 65536.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X1) < 2^31.

(* 1.4 (TSB2_RA 0x8cca4 .. the join 0x8cdf0 or the memcpy jal 0x8cd5c): block_start += len (through s1 = s, slot 184's shadow);
   s7 = strm; s1 = strm->state; _tr_flush_bits (0x95cc8); flush_pending inline: s2 = s+40 (pending, 64-bit), s0 = strm+32
   (avail_out, lwu), s3 = MIN; s3 = 0 -> the join; else s10 = SHB (slot 208), s5 = s+32 (pending_out), memcpy. *)
Lemma stoA_finB : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m j168 j192 j200 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb X3 m' j168 j192 j200 zp1 zp2 zp3 zresv
      /\ ((fp_len X3 = 0 /\ exists (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y27 y28 y29 y30 y31 : word),
             ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 (wz last) y23 y24 y25 (wz (dl_As L + 5928)) y27 y28 y29 y30 y31)
                     F (wz STA_JOIN) fc None m' (seg_rom asegs))
          \/ (0 < fp_len X3 /\ exists (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
             ms = MS (mkR (wz STA_MC9_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (dl_S L + 32)) (wz (dl_As L))
                          (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X3))))) (wz (dl_Ab L + ds_pending_out X3)) (wz (fp_len X3))
                          y13 y14 y15 y16 y17 (wz (dl_As L + 40)) (wz (fp_len X3)) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 32)) (wz last) (wz (dl_S L))
                          (wz (gsh (dl_S L + 32))) (wz (gsh (dl_As L + 32))) (wz SHB) x27 y28 y29 y30 y31)
                     F (wz e_asan_memcpy) fc None m' (seg_rom asegs))))
    (MS (mkR (wz STA_TSB2_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz len) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz last)
             (wz (gsh (dl_As L))) x24 (wz SHB) (wz (dl_As L + 5928)) x27 x28 x29 x30 x31)
        F (wz STA_TSB2_RA) fc None m (seg_rom asegs)).
Proof.
  intros until zresv. intros AM W. winv_intro W. unfold STA_TSB2_RA, STA_JOIN, STA_MC9_RA, e_asan_memcpy in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N2_INs as INs. pose proof N2_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _ & _ & _ & _ & _ & _ & _ & K3po).
  assert (K2s : ds_strm X2 = ds_strm X1) by (subst X2; reflexivity).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; exact K2s).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Sb _ _ LAY) as QSb. pose proof (la_zb _ _ LAY) as Qzb.
  pose proof (la_sb _ _ LAY) as Qsb. unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb, Qsb.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ SEPos _ _ _ SEPob SEPoS _]. unfold apart in SEPos, SEPob, SEPoS.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUfA.
  open_DST ST. open_A GA.

  (* ld a0,184(sp); lbu (block_start's shadow); bnez; ld a0,152(s1); add a0,a0,s0; sd a0,152(s1) *)
  zstep. zstep. sl.
  zs. zstep. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DST haI asegs mm L X2) end.
  { pose proof (la_sw _ _ LAY) as Q1. pose proof (la_sp _ _ LAY) as Q2. pose proof (la_sh _ _ LAY) as Q3. pose proof (la_sb _ _ LAY) as Q4. unfold apart in Q1, Q2, Q3, Q4.
    clear - GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 MUfA Q1 Q2 Q3 Q4 hA1 hA2 hA3 hA4 hA5.
    tr_groupsA MUfA. subst X2.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0]. }
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUfA.

  (* lbu a0,0(s7); bnez; ld s7,0(s1) (strm); add a0,s7,56; srl; add; lbu; bnez; ld s1,0(a0) (strm->state); mv a0,s1; jal *)
  zstep. sl. zs. zstep. ck3. sl. zs. zstep. zstep. clear GA.
  call (TRFB Σ L X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI2. } 1:{ exact RPB3. } 1:{ reflexivity. }
  fold X3 in POST. rewrite EU in PC. name_mem mC.
  assert (OUT2 : dout asegs mC L rest0 (ds_strm X3))
    by (rewrite ES; eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]).
  assert (WI3 : WI mb X3 mC j168 j192 j200 zp1 zp2 zp3 zresv).
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|]. split; [unfold FRMS, stoA_slots, stoA_saved; cbn [app]; exact FRL|].
    split; [exact POST|]. split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
    split; [exact OUT2| rewrite ES; exact ROOM]. }
  clear ST2 MUf. pose proof POST as STd. open_DST POST. open_A GA.

  (* add s2,s1,40; srl s4; add s4; lbu (pending's shadow); bnez; add s0,s7,32; srl s8; add s8; lb (avail_out's shadow);
     ld s3,0(s2) (pending, 64-bit); bnez; lwu a0,0(s0) (avail_out) *)
  zstep. ck3. sl.
  zstep. zstep. zstep. zstep. zs. sl.
  zs.
  assert (FL : 0 <= fp_len X3 /\ fp_len X3 <= cs_avail_out (ds_strm X1) /\ fp_len X3 <= ds_pending X3).
  { unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending X3)); lia. }
  assert (EL : fp_len X3 = if cs_avail_out (ds_strm X1) <? ds_pending X3 then cs_avail_out (ds_strm X1) else ds_pending X3).
  { unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  (* bltu s3,a0 (pending < avail_out keeps s3 = pending); else mv s3,a0 *)
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X1) <? ds_pending X3) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending X3)) with (wz (fp_len X3)) by (f_equal; lia). apply evt_done. reflexivity.
    - zstep. replace (wz (cs_avail_out (ds_strm X1))) with (wz (fp_len X3))
        by (f_equal; rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending X3)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->. clear EL.
  (* beqz s3 -> the join *)
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  { apply evt_done. exists mC. split; [exact WI3|]. left. split; [lia| do 26 eexists; reflexivity]. }

  (* add a0,s7,24; srl; ld s10,208(sp) (SHB); add; lbu (next_out's shadow); bnez; add s5,s1,32; srl s9; add s9; lbu; bnez;
     ld a0,0(a0) (next_out); ld a1,0(s5) (pending_out); mv a2,s3; jal *)
  zstep. zstep. zstep. zstep. zstep. sl.
  zstep. ck3. sl.
  zstep. zstep. zstep. zstep.
  apply evt_done. exists mC. split; [exact WI3|]. right. split; [lia|]. rewrite ES. do 12 eexists; reflexivity.
Qed.

(* 1.4 (MC9_RA 0x8cd60 .. the join 0x8cdf0): next_out += len, total_out += len (strm in s7), avail_out -= len (s0),
   pending -= len (s2); pending = 0 -> pending_out = pending_buf (s1 + 16); s10 = s + 5928 (slot 80) for the join. *)
Lemma stoA_finC : forall (flen : Z) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (me2 : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  flen = fp_len X3 -> 0 < flen -> mem_inv asegs me2 ->
  (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm X3) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L X3 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y23 y24 y25 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 (wz last) y23 y24 y25 (wz (dl_As L + 5928)) y27 y28 y29 y30 y31)
              F (wz STA_JOIN) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail X3 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail X3 flen) k1 k2 k3 k4 k5)))
    (MS (mkR (wz STA_MC9_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_S L + 32)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (dl_As L + 40)) (wz flen) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 32)) (wz last) (wz (dl_S L)) (wz (gsh (dl_S L + 32))) (wz (gsh (dl_As L + 32))) (wz SHB) x27
             x28 x29 x30 x31)
        F (wz STA_MC9_RA) fc None me2 (seg_rom asegs)).
Proof.
  intros until h5. intros Eflen FP MI AM2 FRL ZS ZSH GA. unfold STA_MC9_RA, STA_JOIN, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof N2_INs as INs.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  pose proof (bits_keep X2) as KK3. cbv zeta in KK3. fold X3 in KK3. destruct KK3 as (K3s & _ & _ & _ & _ & _ & _ & _ & K3po).
  assert (ES : ds_strm X3 = ds_strm X1) by (rewrite K3s; subst X2; reflexivity).
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X3) /\ flen <= ds_pending X3).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending X3)); lia. }
  pose proof RAO as RAO3. rewrite <- ES in RAO3.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zhide.

  (* ld a0,24(s7); ld a1,0(s5); add a0,a0,s3; sd a0,24(s7); add a0,s7,40; add a1,a1,s3; sd a1,0(s5) *)
  zs. zs. zstep. zs. zstep. zstep. zs.
  (* srl; add; lbu (total_out's shadow); bnez; ld a1,0(a0); add; sd *)
  ck3. sl. zs. zstep. zs.
  (* lb a0,0(s8); ld s10,80(sp) (s + 5928); bnez; lw a0,0(s0); subw; sw (avail_out) *)
  zstep. zstep. sl. zs. zs. zs.
  (* lbu a0,0(s4); bnez; ld a0,0(s2); sub; sd (pending); bne a0,s3 -> the join *)
  zstep. sl. zs. zstep. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. do 27 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  - (* add a0,s1,16; srl; ld a2,208(sp); add; lbu; bnez; lbu a1,0(s9); bnez; ld a0,0(a0) (pending_buf); sd a0,0(s5) (pending_out) *)
    zstep. zstep. zstep. zstep. zstep. sl. zstep. sl. zs. zs.
    apply evt_done. do 27 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.
End FN2.
