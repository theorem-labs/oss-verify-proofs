(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 91 of its 106 lines of code are new or changed and 460 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzIA/IR14_W1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_dkit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_Init14S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
(** a 32-bit load ([lw] / [lwu]) of a small literal cell *)
Local Ltac zl := zstep; rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

(** the mode-check pieces: [lw] of mode HEAD (16180), [addw] with -16180, the [bltu 31] falls through *)
Lemma ir14w1_swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 ->
  bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> Hk H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in H, Hk. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
Local Ltac ir_mode_head := zstep; try (rewrite (sx32_wz 16180) by lia).
Local Ltac ir_mode_sub := try (rewrite (ir14w1_swrap32_sub 16180 16180 _ eq_refl) by lia).

Section IRW1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ir14_w1 : ir14_w1S RT.
Proof using AF.
  unfold ir14_w1S. intros until m.
  intros LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK STK CC MI HA LOW ING INA CELLS GA.
  unfold IA14_IRESET, IA14_IRESET_RA_MEMSET, e_asan_memset, ir14_saved in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 144) with (spr + -144) by lia.
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (spr + -144)) = spr + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -144, spr); (S, S + 112); (A, A + 168)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(spr + -144, spr); (S, S + 112); (A, A + 168)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  (* the stream's last 24 bytes cut at data_type (4) and the 20 after it *)
  apply (rw_cells_split_CB asegs m S
           (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)])
           24 jrest [] [4; 20]%nat) in CELLS; [| reflexivity].
  unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [mk_CB_cells app] in CELLS.
  unfold ia14_scal in GA.
  carve_frame 144%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-144; the 13 saves *)
  zstep. do 13 zstep.
  (* li a2,-2; beqz a0 *)
  zstep. zstep; try brF.
  (* auipc; ld a1 (the shadow-offset GOT cell); ld s6 *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_head. zstep. zstep. zstep. ir_mode_sub. zstep. zstep. ir_br_false.
  (* inflateReset2(strm, state->wbits): wbits (68) = reqbits (64), so no window free *)
  zstep. sl. zstep.
  zstep. ck3. sl.
  zstep. ck3. zl. sl. zl. zstep; try brT.
  (* wrap := reqwrap *)
  zstep. ck3. sl.
  zstep. ck3. zl. sl. zs.
  (* wsize, whave, wnext := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_head. zstep. ir_mode_sub. zstep. zstep. ir_br_false.
  (* total := 0; total_in := 0; data_type := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* add s2,s0,16; li a2,16; li a1,0; jal __asan_memset *)
  zstep. zstep. zstep. zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact FR|].
  split; [unfold ir14_strm3, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS| unfold ia14_scal; exact GA].
Qed.

End IRW1.
