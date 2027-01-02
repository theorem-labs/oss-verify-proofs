(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface Zp_fw_model Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface ZChecksum DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_defl_iface Zp_fwA_defs Zp_bkit Zp_fwA_w0.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KRzUD.
Ltac2 kr_t_Zp_fwA_high () := "C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums1Z02I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AbC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_lbC56Stdlib6ZArith6BinInt1Z3mulI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AhC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_hsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_ApC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_wsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep5dl_AwK47Corelib4Init9Datatypes4list01K47Corelib4Init9Datatypes4list02K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4prod01I47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B=Zp_defl_iface4fw_WC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5munchC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem7mem_invK47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6ZA_kit3zshC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1P7Zp_drep4dl_SC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells5csizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC47Corelib4Init5Logic7iff_symC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z:pow_nonnegK46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t03I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState<unsigned_litC45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions;bv_unsignedK99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell05K99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame;stk_releaseC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells:cells_sizeC47Corelib4Init3Nat3addC47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface6ret_stI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3mkRC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec7seg_romK4ELinuxProcessSemantics5Riscv7Prelude4tree01K47Corelib4Init9Datatypes6option01K4ELinuxProcessSemantics5Riscv7Prelude4tree02C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState2MSC4ELinuxProcessSemantics?LinuxProcessSem6BvBase@le_bytes_to_wordC45stdpp9bitvector;definitions:bv_extractC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec9b_addsextC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4StepDunsigned_Z_to_bv_addC56Stdlib6ZArith6BinInt1Z9add_assocC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast7sf_reflC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses;rew_iff_revC45stdpp9bitvector;definitions9bv_signedC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec6v_addiC56Stdlib6ZArith6BinInt1Z7add_0_rC4ELinuxProcessSemantics5Riscv7Prelude4sextC4ELinuxProcessSemantics5Riscv3Sem5alu64C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit6Common8PropExec8alu_addiK4ELinuxProcessSemantics5Riscv5Instr5instr08C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast8sf_congTC45stdpp9bitvector;definitions6bv_notC45stdpp9bitvector;definitions6bv_andC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6MState6ret_pcC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step@Z_to_bv_lit_selfK4ELinuxProcessSemantics5Riscv5Instr5instr04K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec8evt_doneC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Exec3evtc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_high7finpostC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame5wmonoC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3stkC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep3DSTC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A8ZGp_drep=zs_call_cellsK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08C45stdpp9bitvector;definitionsDZ_to_bv_obligation_1K45stdpp9bitvector;definitions2bv01K4ELinuxProcessSemantics5Riscv5Instr5instr06C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics:fetch_wordC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics8is_ecallC4ELinuxProcessSemantics5Riscv7DecodeC:decode_anyC45stdpp9bitvector;definitions6bv_addC4ELinuxProcessSemantics5Riscv7Prelude9bvmap_setK4ELinuxProcessSemantics5Riscv3Sem4core01K4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics>machine_result01C47Corelib4Init5Logic8eq_transC47Corelib4Init5Logic6eq_symC47Corelib4Init5Logic7f_equalC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast6sf_ad1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast=sf_addr_ztobvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_load8_directC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast?sf_install_loadC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K47Corelib4Init5Logic2ex01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib8StepFast;sf_evt_stepC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8Zp_dimgA3haIK47Corelib7Numbers7BinNums1Z01K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K47Corelib4Init9Datatypes4unit01I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00K4ELinuxProcessSemantics5Riscv5Instr5msize04K47Corelib4Init9Datatypes4bool01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool02I4ELinuxProcessSemantics5Riscv5Instr5instr00I4ELinuxProcessSemantics5Riscv3Sem4core00I4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3SHBI47Corelib4Init9Datatypes3nat00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00K47Corelib4Init9Datatypes3nat01I47Corelib4Init5Logic4True00I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201K47Corelib7Numbers7BinNums1N01C46Stdlib9micromega8ZifyInst7Inj_Z_ZK4ELinuxProcessSemantics5Riscv5Instr5aluop01C4ELinuxProcessSemantics5Riscv3Sem2w1C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zp_fwA_defs6FW_EPI".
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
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

Ltac join_x8 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?A None (TNode (TNode (TNode ?N16 (Some _) ?N24) ?x4 ?R12) ?x2 ?R6)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode A None (TNode (TNode (TNode N16 (Some v) N24) x4 R12) x2 R6)) F (wz pcj) fc None m rom))
  end.

Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?LL ?x1 (TNode (TNode ?N17 (Some _) ?N25) ?x5 ?R13)) None ?RR) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut bsegs (fun ms' => ms' = MS (TNode (TNode LL x1 (TNode (TNode N17 (Some v) N25) x5 R13)) None RR) F (wz pcj) fc None m rom))
  end.

Section HI.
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
  [C8 (wz (dl_ws L - 262)); C8 (wz (Z.shiftr (s + 104) 3 + SHB)); C8 (wz (s + 104)); C8 (wz (s + 172)); C8 (wz (dl_ws L));
   C8 (wz (Z.shiftr (s + 80) 3 + SHB)); C8 (wz (s + 80)); C8 (wz (Z.shiftr s 3 + SHB)); C8 (wz (Z.shiftr (s + 96) 3 + SHB)); C8 (wz (s + 96)); C8 (wz s);
   C8 (wz (Z.shiftr (s + 180) 3 + SHB)); C8 (wz (Z.shiftr (s + 172) 3 + SHB))] ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf (dl_ws L) (dl_hs L) X.
Hypothesis INS : ds_insert X = 0.

Lemma H_INs : In (dl_As L, 5968) (rt_live RT Σ).
Proof.
ltac2:(KRzUD.kr_run_zd (kr_t_Zp_fwA_high ()) ["HI"] "p;1p;2p;3p;4p-1g0000R0p4p710p8g000Gj1ETg001aj10Tg002Fj14Tg002kj17Tg003Ij2>Tg003ij1=Tg005Cj1<Tg006]j28Tg007:j31Tg007Tj1;Tg008nj1:Tg00:Hj19Tg00;bj1DTg00=<j1CTg00>Vj1BTg00?6j35TP0j32Tg00?Vj2?Tg00@0j3@Tg00@Jj36Tg00@dj4ATg00ADR0P0f1f0CAp=3p,2LVp,1LR1#Eg00Ab#0R2#4#4#4#0#4#0#0#0#0#0#0#7'3R31>00R0%=1%<1%02#7'8'3;13%;1%72R2%:1'8'3R4%91%D1,82R2'3R5%C1/32R2%B0R19503R6550R7550R85509203A1043A2038A1053A2037A1023A2036A1033A20311?033@36363636O2o"). Qed.

Definition finpost (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (dF : deflate_state) (zp1 zp2 zp3 : list byte) (zresv : word) : machine_state -> Prop :=
  fun ms => exists (v : word) (m' : mem),
      ret_st ra0 (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
      /\ munch (fw_W L lo sp) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp
      /\ DST haI bsegs m' L dF /\ rw_cells bsegs m' S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) /\ zsh bsegs m' S 14.

Lemma fwA_epi : forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m0 m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word) (dF : deflate_state),
  munch (fw_W L lo sp) m0 m -> wmono bsegs m0 m -> mem_inv bsegs m -> stk bsegs m lo (sp + -288) ->
  DST haI bsegs m L dF -> rw_cells bsegs m (sp + -288) FRa -> rw_cells bsegs m (sp + -208) FRb -> rw_cells bsegs m S (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) -> zsh bsegs m S 14 ->
  evt bsegs (finpost F fc m0 dF zp1 zp2 zp3 zresv)
    (MS (mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz FW_EPI) fc None m (seg_rom bsegs)).
Proof using LO LOS SPH C72.
  intros until dF. intros MU WM MI STK ST FRa0 FRb0 ZS ZSH. unfold finpost, FW_EPI, fwA_saved in *. unfold S, FRa, FRb in *. cbn [app] in FRb0 |- *.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  eapply (stk_release bsegs) in FRa0; [| exact STK| lia]. clear STK. cbn [cells_size csize Nat.add] in FRa0. rewrite C72 in FRa0. cbn [Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRa0.
  replace (sp + -288 + 80) with (sp + -208) in FRa0 by lia.
  do 13 zstep. release_frame FRb0 FRa0 sp. zstep. zstep.
  apply evt_done. do 2 eexists. split; [unfold ret_st; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact FRa0|]. split; [exact ST|]. split; [exact ZS| exact ZSH].
Qed.

End HI.
