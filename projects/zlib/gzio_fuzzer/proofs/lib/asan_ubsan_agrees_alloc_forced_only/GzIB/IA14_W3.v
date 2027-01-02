(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/U/RASlot_M5F.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its numbers changed; 51 of its 62 lines of code are new or changed and 4980 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzIB/IA14_W3.v of this fuzz target, with its module paths changed. *)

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
Local Ltac nt := first [ if_false | brF ].

Section W3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ii14_w3 : ii14_w3S RT.
Proof using AF.
  unfold ii14_w3S. intros until m. intros CTX BLK MI HA LOW ING INA CELLS GA.
  unfold IA14_RA_MEMSET, IA14_RA_IRESET, IA14_IRESET2 in *.
  destruct CTX as (LO & LOS & SPH & RS1 & RS2 & RS3 & RS4 & RG1 & RG2). unfold ZA_SEGTOP in RS3.
  destruct BLK as (A0 & A8 & ALO & SA).
  replace (sp - 80) with (sp + -80) by lia.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(S + 56, S + 64); (A, A + 168)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(S + 56, S + 64); (A, A + 168)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  unfold ia14_strm1, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [app] in CELLS. unfold ia14_scal in GA.
  zhide.
  (* mv a0,s8; add s2,s8,56; its shadow (s8); the check *)
  zstep. zstep. zstep. zstep. zstep. sl.
  (* UBSan: A 8-aligned; strm->state := A *)
  zstep; try ia_al8 A. zs. zstep; try nt.
  (* A's shadow *)
  zstep. zstep. zstep. sl.
  (* mv a1,s4; state->strm := strm *)
  zstep. zs.
  (* mode := HEAD (16180) at A + 8, its shadow first *)
  zstep. ck3. sl. zstep. zstep. zs.
  (* jal inflateReset2 *)
  zstep.
  apply evt_done. do 5 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold ia14_strm2, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS| unfold ia14_scal; exact GA].
Qed.

End W3.
