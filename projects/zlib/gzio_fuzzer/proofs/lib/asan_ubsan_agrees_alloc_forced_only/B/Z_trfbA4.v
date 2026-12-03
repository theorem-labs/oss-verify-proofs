(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_fb8.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 58 of its 73 lines of code are new or changed and 109 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA4.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fbtail Z_tr_fb1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_trees_iface Z_trbtA_iface Z_trfbA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation wuF_PB := P.Z_tr_fbtail.wuF_PB.
Section DEC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_decA : forall Σ c Q X mb SL OL d,
  0 <= mb <= 18 -> 0 <= SL < 2^64 -> 0 <= OL < 2^64 -> BINV 65536 X ->
  d = (if (wrap64 (len + 4) <=? OL) && is_some buf then 2 else if SL =? OL then 0 else 1) ->
  (d = 2 -> TK_TSB RT Σ0 L buf len last lo r me Σ c Q X) ->
  (d = 0 -> TK_STA RT Σ0 L buf len last lo r me Σ c Q X) ->
  (d = 1 -> TK_DYN RT Σ0 L buf len last lo r me Σ c Q mb X) ->
  TK_DEC RT Σ0 L buf len last lo r me Σ c Q mb SL OL X.
Proof using AF CTX.
  intros Σ c Q X mb SL OL d Rmb RSL ROL BI Ed KS K0 K1. unfold TK_DEC. intros F fc. intros until j. intros m TI0. unfold TFB_DEC.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ _ _ _ LV _ _ _ _ BOK RL RLA].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  pose proof BI as (RBV & RBB & RPD). lay_openA LAY.
  destruct DR as [DZ ST]. pose proof (st_D _ _ _ _ _ _ ST) as GD. open_D GD.
  pose proof (de_art _ _ _ _ _ _ ENV) as HA. pose proof (de_mi _ _ _ _ _ _ ENV) as MI.
  destruct buf as [off|]; cbn [buf_ptrA is_some] in *.
  -
    pose proof BOK as [Roff Roff2].
    zstep. br_false. zstep. zstep. br_cases K.
    +
      rewrite wrap64_id in Ed by lia. rewrite (proj2 (Z.leb_gt _ _)) in Ed by lia. cbn [andb] in Ed.
      zstep. reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). ck3. sl. zs. zstep. br_cases K2.
      * rewrite (proj2 (Z.eqb_neq _ _) K2) in Ed. eapply (K1 Ed). exact TI0.
      * rewrite (proj2 (Z.eqb_eq _ _) K2) in Ed. subst SL. eapply (K0 Ed). exact TI0.
    +
      rewrite wrap64_id in Ed by lia. rewrite (proj2 (Z.leb_le _ _)) in Ed by lia. cbn [andb] in Ed.
      zstep. zstep. zstep. zstep. zstep.
      eapply (KS Ed). exact TI0.
  -
    rewrite Bool.andb_false_r in Ed.
    zstep. br_true.
    zstep. reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). ck3. sl. zs. zstep. br_cases K2.
    + rewrite (proj2 (Z.eqb_neq _ _) K2) in Ed. eapply (K1 Ed). exact TI0.
    + rewrite (proj2 (Z.eqb_eq _ _) K2) in Ed. subst SL. eapply (K0 Ed). exact TI0.
Qed.
End DEC.
