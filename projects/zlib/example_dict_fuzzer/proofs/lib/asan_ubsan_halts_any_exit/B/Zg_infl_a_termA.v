(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_a_term Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_infl_fastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Local Ltac lia ::= gi_lia_tuned.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.islia ::= gi_islia.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_with XO f ::= gi_isep_with XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_win XO f ::= gi_isep_win XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A.ZG_dkit.cell_eq ::= gi_cell_eq.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_c_kitA.ma_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Section A_TERM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma arm_DONE_okG : forall flush, arm_stmtg RT flush DONE PC_DONE arm_DONE.
Proof.
  intros flush X [s c r] Σ x11 x12 ms EF HL XO HS HW HT HP HM. rewrite P.Z_infl_a_term.arm_DONE_eq.
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_DONE. zstep. zstep. zstep. zstep. zstep. if_true.
  apply evt_done. split; [| exact HP].
  cbn [IPOST]. eapply ILEAVE_intro; try reflexivity.
  - eapply (IMEML_of_IMEM X s c r); [| reflexivity..].
    apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
Qed.

Lemma arm_BAD_okG : forall flush, arm_stmtg RT flush BAD PC_BAD arm_BAD.
Proof.
  intros flush X [s c r] Σ x11 x12 ms EF HL XO HS HW HT HP HM. rewrite P.Z_infl_a_term.arm_BAD_eq.
  iarm_open HL. ix_open XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_BAD. zstep. zstep. zstep. if_true.
  apply evt_done. split; [| exact HP].
  cbn [IPOST]. eapply ILEAVE_intro; try reflexivity.
  - eapply (IMEML_of_IMEM X s c r); [| reflexivity..].
    apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
Qed.

Lemma arm_MEM_okG : forall flush, arm_stmtg RT flush MEM PC_MEM arm_MEM.
Proof.
  intros flush X [s c r] Σ x11 x12 ms EF HL XO HS HW HT HP HM. rewrite P.Z_infl_a_term.arm_MEM_eq.
  iarm_open HL. ix_open XO.
  unfold PC_MEM. zstep. zstep.
  apply evt_done. split; [| exact HP].
  cbn [IPOST]. eapply IRET_intro; try reflexivity.
  - eapply (IMEML_of_IMEM X s c r); [| reflexivity..].
    apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                     | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0].
  - exact HA.
  - intros E; discriminate E.
Qed.
End A_TERM.
