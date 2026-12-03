(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Checksum/Lib/TacDiet2.v, lines 7-9, 12-15, 99-532, 632-635, 657-661, 693-763, 885-912, 1050-1151, comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/ubsan_halts_any_exit/Lib/Tac.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA StoreFast Mem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zf_h_skit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* test_sync(compr = C, comprLen = CL, uncompr = U, uncomprLen = UL): 0x84f44 addi sp,-128; sd zero,0(sp); 12 sd;
   s0 = usp; and sp,-32; s1 = sp; s4 = UL; s5 = U; s3 = CL; the GOT loads (shadow base -> s10, the UAR flag);
   s7 = C; the flag is set; li a0,192; jal __asan_stack_malloc_2 *)
Lemma tsy_wA0 : forall (usp lo C CL U UL : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 128 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> tsy_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (j1 j2 j3 : list byte),
      ms = entry_stF (wz F_RA_SM) (wz (usp + -128)) gp tp t0 t1 t2 (wz usp) (wz (usp + -128))
             (wz 192) a1' a2' (wz UL) a4 a5 a6 a7 s2 (wz CL) (wz UL) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc F_STACK_MALLOC2 m1
      /\ munch [(usp - 128, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -128)
      /\ rw_cells bsegs m1 (usp + -128) ([C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_stF ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz CL) (wz U) (wz UL) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc F_TEST_SYNC m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_stF, F_TEST_SYNC, F_STACK_MALLOC2, F_GOT_SHOFF, F_SHOFF, F_GOT_UAR, F_UAR, tsy_saved, F_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 128, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 128%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 128 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  tsy_zhide.
  do 14 lstep.
  lstep.
  lstep. rewrite (tsy_land_m32 (usp + -128)) by lia. replace (32 * ((usp + -128) / 32)) with (usp + -128) by (Z.div_mod_to_equations; lia).
  (* mv s1; mv s4; mv s5; mv s3; auipc; auipc; ld a2 (GOT); ld a1 (GOT); lw a2 (the flag); then drop the far GOT cells
     before ld s10 (a far ro_cells hypothesis makes solve_load_base build a huge nat: compress's u2_wA0 clears them too) *)
  do 9 tsy_xstep. clear G1 G3 G4.
  tsy_xsteps_to 0x41358%Z.
  apply evt_done. do 6 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

Lemma tsy_wA16 : forall (usp lo C CL U UL : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem),
  stk bsegs m lo usp -> lo <= usp - 144 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> tsy_consts m -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jg0 jg1 j1 j2 j3 : list byte),
      ms = entry_stF (wz F_RA_SM) (wz (usp + -144)) gp tp t0 t1 t2 (wz usp) (wz (usp + -144))
             (wz 192) a1' a2' (wz UL) a4 a5 a6 a7 s2 (wz CL) (wz UL) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6
             F fc F_STACK_MALLOC2 m1
      /\ munch [(usp - 144, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (usp + -144)
      /\ rw_cells bsegs m1 (usp + -144)
           ([CB 8 jg0; CB 8 jg1; C8 (wz 0); CB 8 j1; CB 8 j2; CB 8 j3] ++ tsy_saved s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
    (entry_stF ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz C) (wz CL) (wz U) (wz UL) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc F_TEST_SYNC m).
Proof.
  intros until m. intros ST LO LOS SPH S32 CC MI.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_stF, F_TEST_SYNC, F_STACK_MALLOC2, F_GOT_SHOFF, F_SHOFF, F_GOT_UAR, F_UAR, tsy_saved, F_RA_SM in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 144, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 144%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 144 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  tsy_zhide.
  do 14 lstep.
  lstep.
  lstep. rewrite (tsy_land_m32 (usp + -128)) by lia. replace (32 * ((usp + -128) / 32)) with (usp + -144) by (Z.div_mod_to_equations; lia).
  (* mv s1; mv s4; mv s5; mv s3; auipc; auipc; ld a2 (GOT); ld a1 (GOT); lw a2 (the flag); then drop the far GOT cells
     before ld s10 (a far ro_cells hypothesis makes solve_load_base build a huge nat: compress's u2_wA0 clears them too) *)
  do 9 tsy_xstep. clear G1 G3 G4.
  tsy_xsteps_to 0x41358%Z.
  apply evt_done. do 8 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(* from __asan_stack_malloc_2's return (a0 = Fr, the fake frame): s2 = s9 = Fr; bnez s2 (taken); spa+24 := Fr;
   s6 = Fr+32; the frame header (magic, descriptor, pc) at Fr; s8 = shad Fr; the shadow poisoning (f1 x4, 00 x14,
   f3 x6); memset(Fr+96, 0, 24) *)
Lemma tsy_wB : forall (usp spa Fr C CL U UL : Z) (jh js jsl : list byte)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0x61c000 <= Fr -> Fr mod 64 = 0 -> (Fr + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 256 < 2^47 -> 0x7fff7f800000 <= spa < 2^63 ->
  0 <= usp < 2^63 -> Fr + 256 <= spa ->
  rw_cells bsegs m Fr [CB 24 jh] -> rw_cells bsegs m (shad Fr) [CB 24 js] -> rw_cells bsegs m (spa + 24) [CB 8 jsl] -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (h0 h1 h2 : word),
      ms = entry_stF (wz F_RA_MS) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz (Fr + 96)) (wz 0) (wz 24) a3 a4 a5 a6 a7
             (wz Fr) (wz CL) (wz UL) (wz U) (wz (Fr + 32)) (wz C) (wz (shad Fr)) (wz Fr) (wz SHB) s11 t3 t4 t5 t6 F fc F_MEMSET m'
      /\ munch [(Fr, Fr + 24); (shad Fr, shad Fr + 24); (spa + 24, spa + 32)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' Fr [C8 h0; C8 h1; C8 h2] /\ rw_cells bsegs m' (shad Fr) tsy_sh0 /\ rw_cells bsegs m' (spa + 24) [C8 (wz Fr)])
    (MS (mkR (wz F_RA_SM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz Fr) a1 a2 a3 a4 a5 a6 a7
             s2 (wz CL) (wz UL) (wz U) s6 (wz C) s8 s9 (wz SHB) s11 t3 t4 t5 t6) F (ret_pc (wz F_RA_SM)) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros F0 F64 FSEG FH SPA USP SEPS HDR SHF SLOT MI.
  unfold entry_stF, F_MEMSET, tsy_sh0, F_RA_SM, F_RA_MS in *.
  unfold shad, SHB in *.
  pose proof (munch_refl [(Fr, Fr + 24); (Fr / 8 + 2147450880, Fr / 8 + 2147450880 + 24); (spa + 24, spa + 32)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (ret_pc (wz 0x851b0)) with (wz 0x851b0) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  assert (EUF : bv_unsigned (wz Fr) = Fr) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; lia).
  assert (E3 : Fr ≫ 3 = Fr / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (SEPH : Fr + 256 <= Fr / 8 + 2147450880 \/ Fr / 8 + 2147450880 + 32 <= Fr) by (clear - F0 FSEG; Z.div_mod_to_equations; lia).
  assert (SEPS2 : Fr / 8 + 2147450880 + 32 <= spa) by (clear - F0 FH SPA; Z.div_mod_to_equations; lia).
  assert (SEPD : 6261192 <= Fr / 8 + 2147450880) by (clear - F0; Z.div_mod_to_equations; lia).
  apply (rw_cells_split_CB bsegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HDR; [| reflexivity]. cbn [mk_CB_cells app] in HDR.
  tsy_zhide.
  (* mv s2,a0; j; mv s9,s2; bnez s2 (taken) *)
  lstep. lstep. lstep. lstep. if_true.
  (* sd s9,24(s1); add s6; lui; auipc; auipc; srl s8 *)
  lstep. lstep. lstep. lstep. lstep. lstep. rewrite ?E3.
  (* addw; add; add; three sd of the header; li a0,-15; add s8,s8,s10 *)
  lstep. lstep. lstep.
  lstep. lstep. lstep.
  lstep. lstep.
  (* the shadow bytes *)
  tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  lstep.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls. tsy_ls.
  (* add a0,s9,96; li a2,24; li a1,0; jal memset *)
  tsy_xsteps_to 0x55cbc%Z.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [try (replace (Fr / 8 + 2147450904) with (Fr / 8 + 2147450880 + 24) by lia); exact MU|].
  split; [exact WM|]. split; [assumption|]. split; [eassumption|]. split; assumption.
Qed.
