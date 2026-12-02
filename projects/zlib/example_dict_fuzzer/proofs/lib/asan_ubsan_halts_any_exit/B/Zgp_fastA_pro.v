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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env Zp_defl_iface Zp_bkit Zp_slowA_defs Zgp_defl_iface2A Zgp_fastA_defs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_dinit_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section PRO.
Variables (L : dlay) (flush lo sp : Z).
Variables (gp tp : word) (me : mem).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.

Ltac word_of_cell FR n z E :=
  lazymatch type of FR with rw_cells _ _ _ ?cs =>
    let c := eval cbn [nth] in (nth n cs (CB 0 [])) in
    lazymatch c with CB 8 ?a =>
      let H := fresh in destruct (le8_of_bytes a ltac:(rewrite length_firstn, ?length_skipn; lazymatch goal with |- context [length ?j] => idtac end; lia)) as (z & H & E); clear H end end.

Lemma fastA_pro : forall (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  evt bsegs (fun ms => exists (m1 : mem) (j0 j32 j176 j192 y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y23 y24 y28 y29 y30 y31 : word),
      ms = MS (fastRA L sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y23 y24 y28 y29 y30 y31) F (wz FA_HEAD) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -320)
      /\ rw_cells bsegs m1 (sp + -320) (FRMF L flush j0 j32 j176 j192 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DEFLATE_FAST) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until fc. intros STK MI CC. unfold ZA_DEFLATE_FAST, fastRA, FRMF, fastA_slots, slowA_saved, FA_HEAD, wnot.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  carve_frame 320%nat STK.
  assert (LEN : length junk = 320%nat) by exact (proj1 (proj1 (proj1 FR))).
  apply (rw_cells_split_CB bsegs _ _ [] 320 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.

  word_of_cell FR 0%nat z0 E0. word_of_cell FR 4%nat z32 E32. word_of_cell FR 22%nat z176 E176. word_of_cell FR 24%nat z192 E192.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  zhide.
  do 4 zstep. do 4 zstep. do 4 zstep. do 4 zstep.

  zstep. brT. zstep. zstep. al8 (dl_As L). zstep. if_true.
  do 5 (try (tryif at_pc 0x8facc%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8facc%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8facc%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8facc%Z then fail else xstep)). xsteps_to 0x8facc%Z. zstep. clear G1.
  xsteps_to 0x8faf4%Z. zstep. clear G2.
  do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). do 5 (try (tryif at_pc 0x8fb54%Z then fail else xstep)). xsteps_to 0x8fb54%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => apply evt_done; exists mm end. exists (wz z0), (wz z32), (wz z176), (wz z192). do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. cbn [app].
  eapply rw_cells_recastG; [exact FR| cbn; repeat split; reflexivity| cbn [cells_bytes cbytes app]; rewrite E0, E32, E176, E192; reflexivity].
Qed.
End PRO.
