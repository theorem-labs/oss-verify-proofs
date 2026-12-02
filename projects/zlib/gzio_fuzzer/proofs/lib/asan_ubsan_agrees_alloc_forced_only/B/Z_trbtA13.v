(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_strnlenw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 84 of its 108 lines of code are new or changed and 434 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trbtA13.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit Z_trbtA_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.

Local Notation wz := (Z_to_bv 64).

Definition BT_RETSM : Z := 0xac238.

Definition btA_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma bt_proA0 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 496 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jj jk : list byte),
      ms = entry_st (wz BT_RETSM) (wz (usp + -480)) gp tp t0 t1 t2 (wz usp) (wz (usp + -480))
             (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 496, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -480)
      /\ rw_cells bsegs m1 (usp + -480) [CB 280 jj] /\ rw_cells bsegs m1 (usp + -200) [C8 a0; CB 88 jk]
      /\ rw_cells bsegs m1 (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_BUILD_TREE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_BUILD_TREE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, btA_saved in *.
  pose proof (munch_refl [(usp - 496, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 480%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 480 _ [] [8; 272; 8; 88; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zs.
  do 13 zstep.
  zstep. zstep.
  rewrite (land_m32 (usp + -480)) by lia. replace (32 * ((usp + -480) / 32)) with (usp + -480) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep. clear G3. zstep. clear G1. zs2. clear G4. zstep. clear G2.
  zs.
  zstep. if_false. zstep. zstep.
  lazymatch type of FR with rw_cells _ ?mm ?A (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?rest) =>
    pose proof (proj1 (rw_cells_app mm A [c0; c1] (c2 :: c3 :: rest)) FR) as [FRa FRb]; clear FR;
    pose proof (rw_cells_merge bsegs mm A [] [c0; c1] [] FRa) as FRc; clear FRa;
    cbn [app cells_size csize Nat.add] in FRb, FRc;
    pose proof (proj1 (rw_cells_app mm _ [c2; c3] rest) FRb) as [FRk FRs]; clear FRb;
    cbn [app cells_size csize Nat.add] in FRs end.
  replace (usp + -480 + Z.of_nat 280) with (usp + -200) in FRk, FRs by lia. replace (usp + -200 + Z.of_nat 96) with (usp + -104) in FRs by lia.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FRc|]. split; [close_cells FRk| exact FRs].
Qed.

Lemma bt_proA16 : forall (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 496 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jj jk jg : list byte),
      ms = entry_st (wz BT_RETSM) (wz (usp + -496)) gp tp t0 t1 t2 (wz usp) (wz (usp + -496))
             (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6
             F fc (e_stack_malloc 1) m1
      /\ munch [(usp - 496, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -496)
      /\ rw_cells bsegs m1 (usp + -496) [CB 280 jj] /\ rw_cells bsegs m1 (usp + -216) [C8 a0; CB 88 jk] /\ rw_cells bsegs m1 (usp + -120) [CB 16 jg]
      /\ rw_cells bsegs m1 (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ZA_BUILD_TREE m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ZA_BUILD_TREE, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, btA_saved in *.
  pose proof (munch_refl [(usp - 496, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 496%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 496 _ [] [16; 8; 256; 8; 88; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zs.
  do 13 zstep.
  zstep. zstep.
  rewrite (land_m32 (usp + -480)) by lia. replace (32 * ((usp + -480) / 32)) with (usp + -496) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. zstep. zstep. clear G3. zstep. clear G1. zs2. clear G4. zstep. clear G2.
  zs.
  zstep. if_false. zstep. zstep.
  lazymatch type of FR with rw_cells _ ?mm ?A (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?rest) =>
    pose proof (proj1 (rw_cells_app mm A [c0; c1; c2] (c3 :: c4 :: c5 :: rest)) FR) as [FRa FRb]; clear FR;
    pose proof (rw_cells_merge bsegs mm A [] [c0; c1; c2] [] FRa) as FRc; clear FRa;
    cbn [app cells_size csize Nat.add] in FRb, FRc;
    pose proof (proj1 (rw_cells_app mm _ [c3; c4] (c5 :: rest)) FRb) as [FRk FRb2]; clear FRb;
    cbn [app cells_size csize Nat.add] in FRb2;
    pose proof (proj1 (rw_cells_app mm _ [c5] rest) FRb2) as [FRg FRs]; clear FRb2;
    cbn [app cells_size csize Nat.add] in FRs end.
  replace (usp + -496 + Z.of_nat 280) with (usp + -216) in * by lia. replace (usp + -216 + Z.of_nat 96) with (usp + -120) in * by lia.
  replace (usp + -120 + Z.of_nat 16) with (usp + -104) in FRs by lia.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FRc|]. split; [close_cells FRk|]. split; [exact FRg| exact FRs].
Qed.
