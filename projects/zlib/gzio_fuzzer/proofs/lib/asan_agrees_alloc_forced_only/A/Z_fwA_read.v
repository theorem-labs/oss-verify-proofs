(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/FillWinModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 77 of its 107 lines of code are new or changed and 417 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_fwA_read.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_read Z_adler32.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface Z_adler32 Z_fwA_defs Z_fwA_w0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 x8 (TNode TEmpty (Some v) TEmpty)) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Section RD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word).

Variables (j0 : list byte) (v8 v16 v24 : word) (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0 : word).
Let S := dl_S L.
Let FRM := (fwA_slots L v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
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

Lemma fwA_r0 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 : word) F (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (more : Z),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -320) FRM -> rw_cells asegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
  zsh asegs m S 14 -> cs_avail_in (ds_strm X) = 0 ->
  evt asegs (eq (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz more) (wz (S + 8)) (wz 0) (wz (Z.shiftr (S + 8) 3 + SHB)) x13 x14 x15 x16 x17
                        (wz SHB) (wz 2) (wz S) (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
                   F (wz FW_HIGH) fc None m (seg_rom asegs)))
    (MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz more) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz 2) (wz 32768)
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29)
        F (wz FW_READ) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until more. intros HA ST FRL ZS ZSH A0. unfold FW_READ, FW_HIGH, fwR, fwA_slots, fwA_saved in *. cbn [app] in FRL |- *. subst S FRM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof R_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zs. rewrite A0. zstep. if_true.
  apply evt_done. reflexivity.
Qed.

Definition r2post (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) (w' : arr) (c : Z) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (m' : mem) (y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y28 y29 : word),
      ms = MS (fwR L sp gp tp (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz SHB) y21 y22 (wz 1) y28 y29)
              F (wz FW_TAIL) fc None m' (seg_rom asegs)
      /\ munch (fw_W L lo sp) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -320)
      /\ DST haI asegs m' L (set_window X w') /\ rw_cells asegs m' (sp + -320) FRM
      /\ rw_cells asegs m' S (zs_call_cells haI L (P.Z_fw_model.rb1_strm X c) zp1 zp2 zp3 zresv) /\ zsh asegs m' S 14.

End RD.
