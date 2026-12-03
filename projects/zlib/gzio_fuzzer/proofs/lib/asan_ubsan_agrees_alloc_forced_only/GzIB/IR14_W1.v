(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 91 of its 107 lines of code are new or changed and 10188 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzIB/IR14_W1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Kit IA_Init14S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
Local Ltac nt := first [ if_false | brF ].
Local Ltac tk := first [ brT | ifT ].
(** a 32-bit load ([lw] / [lwu]) of a small literal cell *)
Local Ltac zl := zstep; rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

(** The IR14_W1 mode-check pieces: [lw] of mode HEAD (16180), [addw] with -16180, the [bgeu 32] falls through *)
Lemma ir14b1_swrap32_sub : forall x k c, c = 18446744073709551616 - k -> 0 <= k < 2^31 -> - 2^31 <= x - k < 2^31 ->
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
Local Ltac ir_mode_sub := try (rewrite (ir14b1_swrap32_sub 16180 16180 _ eq_refl) by lia).
Local Ltac ir_nt := first [ ir_br_false | nt ].

Section IRW1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ir14_w1 : ir14_w1S RT.
Proof using AF.
  unfold ir14_w1S. intros until m.
  intros LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK STK CC MI HA LOW ING INA CELLS GA.
  unfold IA14_IRESET2, IA14_IRESET in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 80) with (spr + -80) by lia.
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU80 : bv_unsigned (wz (spr + -80)) = spr + -80) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -80, spr); (A + 16, A + 24); (A + 64, A + 72)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(spr + -80, spr); (A + 16, A + 24); (A + 64, A + 72)] m m' -> wmono bsegs m m' ->
                          ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  unfold ia14_strm2, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [app] in CELLS.
  unfold ia14_scal in GA.
  carve_frame 80%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 80 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-80; the 9 saves *)
  zstep. do 9 zstep.
  (* beqz a0; UBSan: strm 8-aligned *)
  zstep; try nt. zstep; try ia_al8 S. zstep; try nt.
  (* auipc; ld a2 (the shadow-offset GOT cell); ld s2 *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc != NULL *)
  zstep. ck3. sl. zstep. zstep; try nt.
  (* zfree != NULL *)
  zstep. ck3. sl. zstep. zstep; try nt.
  (* state != NULL *)
  zstep. ck3. sl. zstep. zstep; try nt.
  (* UBSan: state 8-aligned; its shadow; state->strm == strm *)
  zstep; try ia_al8 A. zstep; try nt.
  ck3. sl. zstep. zstep; try nt.
  (* mode in [HEAD, HEAD + 32) *)
  zstep. ck3. sl.
  ir_mode_head. zstep. zstep. zstep. ir_mode_sub. zstep. zstep; try ir_nt.
  (* state = strm->state again (its shadow re-read) *)
  zstep. sl. zstep.
  (* windowBits 31: not negative; wrap = (31 >> 4); 31 < 48 so windowBits &= 15; wrap + 5; windowBits != 0 *)
  zstep; try nt.
  zstep. zstep. zstep; try nt.
  zstep. zstep. zstep; try tk.
  (* windowBits & ~7 == 8 *)
  zstep. zstep. zstep; try nt.
  (* the state != NULL and 8-aligned (UBSan) *)
  zstep; try nt. zstep; try ia_al8 A. zstep; try nt.
  (* window: its shadow, the load (NULL); add s0,s3,68; beqz (taken: no free) *)
  zstep. ck3. sl. zstep. zstep. zstep; try tk.
  (* wrap := 6 *)
  zstep. ck3. sl. zs.
  (* reqwrap := 6 *)
  zstep. ck3. sl. zs.
  (* wbits := 15 (at s0 = A + 68) *)
  ck3. sl. zs.
  (* reqbits := 15 *)
  zstep. ck3. sl. zs.
  (* the 9 restores; add sp,sp,80; j inflateReset *)
  do 9 lstep. lstep.
  release_frame FR STK spr.
  lstep.
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
  split; [unfold ia14_strm2, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS| unfold ia14_scal; exact GA].
Qed.

End IRW1.
