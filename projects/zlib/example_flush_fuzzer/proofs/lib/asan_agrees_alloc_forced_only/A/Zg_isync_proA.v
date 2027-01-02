(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/Lib/TacDiet2.v, lines 7-9, 12-15, 99-532, 632-635, 657-661, 693-763, 885-912, 1050-1151, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/Tac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZA_kit Z_infl_defsA Z_infl_proA2 Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

(** W0, the caller's sp a multiple of 32: the frame base is usp - 224 *)
Lemma isy_wA0 : forall (usp lo S : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 224 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (j : list byte),
      ms = entry_st (wz ISY_RA1) (wz (usp + -224)) gp tp t0 t1 t2 (wz usp) (wz (usp + -224))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 224, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -224)
      /\ rw_cells asegs m1 (usp + -224) (C8 (wz 0) :: CB 112 j :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ISY_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ISY_ENTRY, ISY_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 224, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 224%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 224 _ [] [8; 112; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-224 ; sd zero,0(sp) ; the 13 saves *)
  do 15 lstep.
  (* add s0,sp,224 ; and sp,sp,-32 *)
  lstep. lstep. rewrite (land_m32 (usp + -224)) by lia. replace (32 * ((usp + -224) / 32)) with (usp + -224) by (Z.div_mod_to_equations; lia).
  (* mv s1,sp ; auipc a1 ; auipc a2 ; ld a2 (the flag's GOT cell) ; ld a1 (the shadow base's GOT cell) ; lw a2 (the flag) ;
     ld s10 (the shadow base) ; mv s2,a0 ; beqz a2 (not taken: the flag is 1) ; li a0,64 ; jal __asan_stack_malloc_0 *)
  zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** W0, the caller's sp = 16 mod 32: the frame base is usp - 240; the probe word and the saves sit 16 higher *)
Lemma isy_wA16 : forall (usp lo S : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk asegs m lo usp -> lo <= usp - 240 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (a1' : word) (jg0 j jg : list byte),
      ms = entry_st (wz ISY_RA1) (wz (usp + -240)) gp tp t0 t1 t2 (wz usp) (wz (usp + -240))
             (wz 64) a1' (wz 1) a3 a4 a5 a6 a7 (wz S) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 240, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -240)
      /\ rw_cells asegs m1 (usp + -240) (CB 16 jg0 :: C8 (wz 0) :: CB 96 j :: CB 16 jg :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc ISY_ENTRY m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, ISY_ENTRY, ISY_RA1, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, isaved_regs in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 240, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 240%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 240 _ [] [16; 8; 96; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 15 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -224)) by lia. replace (32 * ((usp + -224) / 32)) with (usp + -240) by (Z.div_mod_to_equations; lia).
  zstep. lstep. lstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. zstep. zstep. if_false. zstep. zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** W1a: from the stack-malloc return (a0 = the fake frame Fr, not 0) to 0xa2280.  Writes the frame slot 112(s1),
    the frame's three header words, and its 8 shadow bytes f1 f1 f1 f1 04 f3 f3 f3.  Leaves s8 = Fr, s9 = shad Fr,
    a1 = -2 (the return code of a failed inflateStateCheck), and falls through `beqz s2` (strm is not NULL). *)
Lemma isy_wB : forall (usp spb Fr S : Z) (jh js j112 : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 < 2^47 -> 0x7fff7f800000 <= spb -> spb + 240 < 2^47 ->
  0 <= usp < 2^63 -> Fr + 64 <= spb -> 0 < S < 2^47 ->
  rw_cells asegs m Fr [CB 24 jh] -> rw_cells asegs m (shad Fr) [CB 8 js] -> rw_cells asegs m (spb + 112) [CB 8 j112] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (x12 x13 : word),
      ms = MS (mkR (wz ISY_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-2)) x12 x13 (wz (-13)) a5 a6 a7 (wz S) s3 s4 s5 s6 s7 (wz Fr) (wz (shad Fr)) (wz SHB) s11 t3 t4 t5 t6)
             F (wz ISY_C) fc None m' (seg_rom asegs)
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 8); (spb + 112, spb + 120)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)] /\ rw_cells asegs m' (shad Fr) ifake_sh
      /\ rw_cells asegs m' (spb + 112) [C8 (wz Fr)])
    (MS (mkR (wz ISY_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) a1 a2 a3 a4 a5 a6 a7 (wz S) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6) F (ret_pc (wz ISY_RA1)) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 F64 FHI FH SPA SPH USP SEPS HS HDR SHF SLOT MI. rewrite (ret_pc_even ISY_RA1) by (unfold ISY_RA1; lia).
  unfold ISY_RA1, ISY_C, ISY_MAGIC, ISY_DESCR, ISY_ENTRY, ifake_sh in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 8); (spb + 112, spb + 120)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 64 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 8 <= Fr) by (Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 8 <= spb) by (Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  zhide.
  (* mv s8,a0 ; bnez a0 (taken: Fr <> 0) *)
  zstep. zstep. ifT.
  (* sd s8,112(s1) ; lui a1 ; auipc a2 ; auipc a3 ; srl s9,s8,3 ; li a4,-13 ; addw a1 ; add a2 ; add a3 ; the 3 header stores *)
  lstep. zstep. zstep. zstep. zstep. rewrite E3. zstep. zstep. zstep. zstep. lstep. lstep. lstep.
  (* li a1,4 ; add s9,s9,s10 ; sb 4 / f3 f3 f3 at 4..7 ; li a1,-15 ; sb f1 at 0..3 *)
  zstep. zstep. ls. ls. ls. ls. zstep. ls. ls. ls. ls.
  (* li a1,-2 ; beqz s2 (not taken: strm <> NULL) *)
  zstep. zstep. ifF.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [first [exact MU| replace (Fr / 8 + 2147450888) with (Fr / 8 + 2147450880 + 8) by lia; exact MU]|].
  split; [exact WM|]. split; [assumption|]. split; [exact HDR|]. split; [exact SHF| exact SLOT].
Qed.
