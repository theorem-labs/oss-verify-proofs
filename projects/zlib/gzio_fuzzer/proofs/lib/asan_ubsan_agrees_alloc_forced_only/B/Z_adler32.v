(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_adler32.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 127 of its 150 lines of code are new or changed and 79 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_adler32.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_adler32.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).

Definition ZA_ADLER32_Z : Z := 0x958c8.

Definition adler32_postA (ra : word) (sp : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(sp - 176, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp.

Definition ad_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma adler32_z_len1_tail : forall (sp lo adler B c : Z) (j0 : list byte)
    (x1 gp tp t0 t1 t2 x8 x9 a0 a2 a3 a4 a5 a6 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem),
  stk bsegs m lo (sp + -176) -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B < 2^47 -> 0 <= c < 256 ->
  bytes_at bsegs m B [Z_to_bv 8 c] -> mem_inv bsegs m -> munch [(sp - 176, sp)] m0 m -> wmono bsegs m0 m ->
  rw_cells bsegs m (sp + -176) (CB 72 j0 :: ad_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evt bsegs (adler32_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_len1 adler c) lo m0)
    (MS (mkR x1 (wz (sp + -176)) gp tp t0 t1 t2 x8 x9 a0 (wz B) a2 a3 a4 (wz (adler mod 2 ^ 32 / 2 ^ 16)) a6 (wz (adler mod 65536))
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz 0x95938) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH HA HB HC BY MI MU WM FR. unfold adler32_postA, ad_saved in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (wz B) = B) by (apply unsigned_lit; lia).
  pose proof (u8ro_read bsegs m B [Z_to_bv 8 c] 0 (Z_to_bv 8 c) (wa (B + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (B + 0) with B in RD by lia.
  assert (EC : bv_unsigned (Z_to_bv 8 c) = c) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (RA : 0 <= adler mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
  set (sum2 := adler mod 2 ^ 32 / 2 ^ 16) in *.
  assert (RS2 : 0 <= sum2 < 65536).
  { subst sum2. split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. pose proof (Z.mod_pos_bound adler (2^32)); lia. }

  do 6 zstep. rewrite EC.

  do 5 zstep. rewrite (P.Z_adler32.csub_mask (adler mod 65536 + c)) by lia.
  set (a := adler_csub (adler mod 65536 + c)).
  assert (RAa : 0 <= a < 65792) by (subst a; unfold adler_csub; destruct (Z.ltb_spec 65520 (adler mod 65536 + c)); lia).

  do 9 zstep. rewrite (P.Z_adler32.csub_mask16 (a + sum2)) by lia.

  do 13 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. do 14 eexists. exists m.
  split; [unfold adler32_len1; fold sum2; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact ST].
Qed.

Lemma adler32_z_len1_specA : forall (sp lo adler B c : Z) (b : byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk bsegs m lo sp -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B < 2^47 -> (B < sp - 176 \/ sp <= B) -> 0 <= c < 256 ->
  bytes_at bsegs m B [Z_to_bv 8 c] -> ro_cells bsegs m (shad B) [C1 b] -> sh_ok b B -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (adler32_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_len1 adler c) lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32_Z) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH HA HB DJ HC BY SHC SHOK CC MI. unfold ZA_ADLER32_Z, adler32_postA.
  destruct CC as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EB : bv_unsigned (wz B) = B) by (apply unsigned_lit; lia).
  assert (E3 : B ≫ 3 = B / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in *.
  pose proof (u8ro_read bsegs m B [Z_to_bv 8 c] 0 (Z_to_bv 8 c) (wa (B + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (B + 0) with B in RD by lia.
  assert (EC : bv_unsigned (Z_to_bv 8 c) = c) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (RA : 0 <= adler mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
  pose proof (P.Z_adler32.srliw16 adler HA) as ES.
  set (sum2 := adler mod 2 ^ 32 / 2 ^ 16) in *.
  assert (RS2 : 0 <= sum2 < 65536).
  { subst sum2. split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. pose proof (Z.mod_pos_bound adler (2^32)); lia. }
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.

  do 14 lstep.
  zstep. lstep. lstep. clear G1. lstep.

  zstep. rewrite ES. do 4 zstep. if_false.

  zstep. if_false.

  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small b) by lia. zstep.
  subst sum2.
  destruct SHOK as [H0 | (H1 & H2)].
  -
    rewrite H0. if_false.
    eapply (adler32_z_len1_tail sp lo adler B c); try eassumption.
  -
    ifT. zstep. zstep.
    assert (EL : Z.land B 7 = B mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite EL. pose proof (Z.mod_pos_bound B 8 ltac:(lia)) as RB8. ifT_s.
    eapply (adler32_z_len1_tail sp lo adler B c); try eassumption.
Qed.

Definition ZA_ADLER32 : Z := 0x963cc.

Lemma adler32_len1_specA : forall (sp lo adler B c : Z) (b : byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk bsegs m lo sp -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B < 2^47 -> (B < sp - 176 \/ sp <= B) -> 0 <= c < 256 ->
  bytes_at bsegs m B [Z_to_bv 8 c] -> ro_cells bsegs m (shad B) [C1 b] -> sh_ok b B -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (adler32_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_len1 adler c) lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH HA HB DJ HC BY SHC SHOK CC MI. unfold ZA_ADLER32.
  do 3 zstep. apply (adler32_z_len1_specA sp lo adler B c b); assumption.
Qed.

Lemma adler32_null_specA : forall (sp lo adler len : Z)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk bsegs m lo sp -> lo <= sp - 176 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 <= len < 2^32 -> len <> 1 -> client_consts m -> mem_inv bsegs m ->
  evt bsegs (adler32_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz 0) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO LOS SPH HA HL HN CC MI. unfold ZA_ADLER32, adler32_postA.
  destruct CC as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  do 3 zstep.
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [72; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 14 lstep.
  zstep. lstep. lstep. clear G1. lstep.
  do 5 zstep.
  if_cases K; zify_cond K; [| exfalso; revert K; rewrite ?unsigned_lit by lia; lia].
  zstep. if_true.
  do 13 lstep. lstep.
  release_frame FR ST sp.
  lstep.
  apply evt_done. do 14 eexists. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST].
Qed.
