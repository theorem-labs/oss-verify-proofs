(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Zh_inflate.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 92 of its 112 lines of code are new or changed and 1194 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_defl_blocks2A.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Zg_defl_ifaceA Z_defl_kitA Zg_defl_kitA Zg_defl_armsA Zg_defl_pendA Zg_defl_blocksA Zg_defl_iface2A.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Lemma cfgA_cell_fast_lib : forall (m : mem) lv, LIB_A m -> 1 <= lv <= 3 -> ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_FAST)].
Proof.
  intros m lv LB H. pose proof (LIB_A_configuration_table m LB) as T. unfold ZA_CFG_TABLE, ZA_DEFLATE_FAST.
  assert (C : lv = 1 \/ lv = 2 \/ lv = 3) by lia.
  destruct C as [-> |[-> | ->]].
  - exact (ro_cells_pick m 0xc8760 _ (firstn 9 LIBC_configuration_table) _ (skipn 10 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 14 LIBC_configuration_table) _ (skipn 15 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc8760 _ (firstn 19 LIBC_configuration_table) _ (skipn 20 LIBC_configuration_table) T eq_refl).
Qed.

Section BLOCKSG2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma cfgA_cell_fast : forall Σ (m : mem) lv, ART RT Σ m -> LIB_A m -> 1 <= lv <= 3 ->
  ro_cells bsegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_FAST)] /\ zsh bsegs m ZA_CFG_TABLE 20.
Proof using AF.
  intros Σ m lv HA LB H. split; [exact (cfgA_cell_fast_lib m lv LB H)| exact (proj2 (cfgA_cell RT AF Σ m 4 HA LB ltac:(lia)))].
Qed.

Definition DKFAG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz 0xa0684) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_FAST)
                         y13 y14 y15 y16 y17 y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_DEFLATE_FAST) fc None m (seg_rom bsegs)).

Lemma defl_run1G2 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (x10 : word),
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  (ds_level X = 0 -> DKSTG RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  (1 <= ds_level X <= 3 -> DKFAG Σ c Q X) ->
  (4 <= ds_level X -> DKSLG RT Σ0 L flush rest0 lo r me Σ c Q X) ->
  DKG RT Σ0 L flush rest0 lo r me 0xa05a8 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Proof.
  intros Σ c Q X x10 LV SG KST KFA KSL. unfold DKG. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM.
  pose proof DR as [ZS ST]. pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.

  zstep. ck3. sl. zs. zstep. if_cases KL0; zify_cond KL0; rewrite ?unsigned_lit in KL0 by lia.
  -
    zstep. zstep. unfold DKSTG in KST. eapply (KST ltac:(lia)). exact DI0.
  - destruct (Z.le_gt_cases (ds_level X) 3) as [L3|L4].
    +
      assert (LV13 : 1 <= ds_level X <= 3) by lia. clear LV.
      destruct (cfgA_cell_fast Σ m (ds_level X) HA LB LV13) as (CFG & ZT). unfold ZA_CFG_TABLE, ZA_DEFLATE_FAST in CFG, ZT.
      zstep. ck3. sl. zs. zstep. zstep. brF. zstep. zstep. brT.
      zstep. zstep. brF.
      zstep. rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
      xstep. xstep. zstep. zstep. brF.
      zstep. zstep.
      match goal with |- context [Z_to_bv 64 (?E + 8)] => replace (E + 8) with (821088 + ds_level X * 16 + 8) by lia end.
      ck3. zstep. zstep. zstep. zstep. slT.
      zstep. zstep. zstep. zstep.
      unfold DKFAG, ZA_DEFLATE_FAST in KFA. eapply (KFA ltac:(lia)). exact DI0.
    +
      assert (LV49 : 4 <= ds_level X <= 9) by lia. clear LV.
      destruct (cfgA_cell RT AF Σ m (ds_level X) HA LB LV49) as (CFG & ZT). unfold ZA_CFG_TABLE, ZA_DEFLATE_SLOW in CFG, ZT.
      zstep. ck3. sl. zs. zstep. zstep. brF. zstep. zstep. brT.
      zstep. zstep. brF.
      zstep. rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16.
      xstep. xstep. zstep. zstep. brF.
      zstep. zstep.
      match goal with |- context [Z_to_bv 64 (?E + 8)] => replace (E + 8) with (821088 + ds_level X * 16 + 8) by lia end.
      ck3. zstep. zstep. zstep. zstep. slT.
      zstep. zstep. zstep. zstep.
      unfold DKSLG in KSL. eapply (KSL ltac:(lia)). exact DI0.
Qed.
End BLOCKSG2.
