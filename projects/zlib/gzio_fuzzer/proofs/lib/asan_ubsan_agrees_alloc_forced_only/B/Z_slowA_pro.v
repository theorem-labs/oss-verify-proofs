(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 59 of its 79 lines of code are new or changed and 1717 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_pro.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface ZG_dinit_kit Z_bkit Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pg := match goal with |- ?g => idtac g end.

Section PRO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (d : deflate_state) (flush lo sp : Z).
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

Lemma slowA_pro : forall (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc,
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  evt bsegs (fun ms => exists (m1 : mem) (j144 j152 j160 j192 j216 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27 : word),
      ms = MS (slowRA L sp gp tp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y26 y27) F (wz SL_HEAD) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -368)
      /\ rw_cells bsegs m1 (sp + -368) (slowA_slots L flush j144 j152 j160 j192 j216 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DEFLATE_SLOW) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH LAY BEL.
  intros until fc. intros STK MI CC. unfold ZA_DEFLATE_SLOW, slowRA, slowA_slots, slowA_saved, SL_HEAD, wnot.
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs47) & (Rw0 & Rw16 & Rw47) & (Rp0 & Rp16 & Rp47) & (Rh0 & Rh16 & Rh47) & (Rb0 & Rb16 & Rb47) & (RS0 & RS8 & RS47 & RStop)). pose proof BEL as BEL'. below_openA BEL'.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  carve_frame 368%nat STK.
  assert (LEN : length junk = 368%nat) by exact (proj1 (proj1 (proj1 FR))).
  apply (rw_cells_split_CB bsegs _ _ [] 368 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.

  word_of_cell FR 18%nat z144 E144. word_of_cell FR 19%nat z152 E152. word_of_cell FR 20%nat z160 E160.
  word_of_cell FR 24%nat z192 E192. word_of_cell FR 27%nat z216 E216.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  zhide.
  do 15 zstep.

  zstep. brT. zstep. zstep. al8 (dl_As L). zstep. if_true.
  xsteps_to 0xa6820%Z. zstep. clear G1.
  xsteps_to 0xa683c%Z. zstep. clear G2.
  xsteps_to 0xa68a4%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => apply evt_done; exists mm end. exists (wz z144), (wz z152), (wz z160), (wz z192), (wz z216). do 19 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. cbn [app].
  eapply rw_cells_recastG; [exact FR| cbn; repeat split; reflexivity| cbn [cells_bytes cbytes app]; rewrite E144, E152, E160, E192, E216; reflexivity].
Qed.
End PRO.
