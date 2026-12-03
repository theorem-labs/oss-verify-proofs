(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 55 of its 70 lines of code are new or changed and 1722 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Z_infl_a_len1A504.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Z_infl_a_len1A.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_hdrJA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_iface504A.
Require Import OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_k504A.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Section A_LEN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenA_direct504 : forall X s c r0 r1 Σ q ms,
  ILOOPk504 RT X (mkW s c r0) Σ PC_LEN_J1 q ms -> len_Q1 X s r0 r1 q -> ix_ok X -> IΣ RT X Σ ->
  0 <= dec_idx1 (is_lenbits s) (ir_hold r1) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  len_two (code_op (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)))) = false ->
  evt asegs (fun ms' => exists q', ILOOPk504 RT X (mkW s c r0) Σ PC_LEN_T q' ms'
                        /\ len_QT X (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) r1 r0 q') ms.
Proof.
  intros X s c r0 r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS RI CPO TWO.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q1, len_K in HQ. hred_in HQ. destruct HQ as (E11 & E17 & E5 & E6 & E15 & E20 & E22 & E16 & E14 & E10 & E30 & E31 & E28 & E7 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *. set (i := dec_idx1 (is_lenbits s) (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_op_range e) as ROP. pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  pose proof (cp_addr_bnd (ix_L X) p i CPO RI ltac:(lia)) as CPR.
  pose proof (len_two_cases _ ROP TWO) as K16.
  zhide. unfold PC_LEN_J1.
  zs. pose proof (code_granule0 RT AF Σ m (ix_L X) p i 2 (cp_addr haII (ix_L X) p + 4 * i + 2) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  pose proof (code_granule0 RT AF Σ m (ix_L X) p i 0 (cp_addr haII (ix_L X) p + 4 * i) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD.
  pose proof (code_rd_valA m (ix_L X) s p i (wa (cp_addr haII (ix_L X) p + 4 * i + 2)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. rewrite zx16_small by lia. clear RD. zs. if_true.
  pose proof (code_rd_opA m (ix_L X) s p i (wa (cp_addr haII (ix_L X) p + 4 * i)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. cbv beta. rewrite (bv8_small (code_op e)) by lia. clear RD.
  zs. zs. zs. br_cases K.
  2:{ exfalso. pose proof (proj2 (opm1_u64 _ ROP) K16) as K'. clear - K K'. lia. }
  zs. zs. zs. zs.
  apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|].
  unfold len_QT. hred. repeat split; reflexivity.
Qed.
End A_LEN.
