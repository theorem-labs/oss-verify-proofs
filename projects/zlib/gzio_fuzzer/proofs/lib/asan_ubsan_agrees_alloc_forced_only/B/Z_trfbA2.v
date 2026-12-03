(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 91 of its 107 lines of code are new or changed and 1721 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel FillWinModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit Z_trees_iface Z_trbtA_iface Z_bkit Z_bkit2 Z_trfbA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

Section PRO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.
Let TI := TINVA RT Σ0 L lo r me.

Lemma tfb_proA : forall (s : deflate_state) (Q : machine_state -> Prop) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  DREP haI bsegs me L s -> denvA RT Σ0 me L (bv_unsigned (r_sp r)) lo ->
  - 2^31 <= ds_level s < 2^31 ->
  (0 < ds_level s -> TK_DET RT Σ0 L buf len last lo r me Σ0 0 Q s) ->
  (ds_level s <= 0 -> TK_DEC RT Σ0 L buf len last lo r me Σ0 0 Q 0 (wrap64 (len + 5)) (wrap64 (len + 5)) s) ->
  evt bsegs Q (MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz (dl_As L)) (wz (buf_ptrA L buf)) (wz len) (wz last) a4 a5 a6 a7
                        (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
                   F (wz ZA_TR_FLUSH_BLOCK) fc None me (seg_rom bsegs)).
Proof using AF CTX.
  intros until fc. intros DR ENV RLV KHI KLO. unfold ZA_TR_FLUSH_BLOCK.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof CTX as [_ SP16 TOP _ _ _ LOW SP0 LV FRM FRS CR TP BOK RL RLA].
  pose proof ENV as [HA MI STK _ _ _ _ _ _ ZSH _ LB].
  pose proof BEL as BEL'. below_openA BEL'. lay_openA LAY.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ0)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (munch_refl (tfW L lo r) me) as MU. pose proof (wmono_refl bsegs me) as WM.
  pose proof (munch_refl [(bv_unsigned (r_sp r) + -128, bv_unsigned (r_sp r))] me) as MUs.
  assert (AM : forall m', munch (tfW L lo r) me m' -> wmono bsegs me m' -> ART RT Σ0 m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ0 me m' _ lo HA LOW MU' WM'). exact (tfW_client RT Σ0 L buf len last lo r me CTX Σ0 0 (za_same_refl0 RT Σ0)). }
  destruct (af_client_consts RT AF Σ0 me HA) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  destruct DR as [DZ ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _].
  unfold tfW in MU, AM.
  carve_frame 128%nat STK.
  do 14 zstep.

  zstep. zs2. al8 (dl_As L). gTi. gTi.
  zstep. zstep. zstep.
  zstep. zstep. clear G1. zstep. clear G2.
  tr_groupsA MUs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  pose proof GA as GA'. open_A GA'.

  zstep. ck3. sl.
  zstep. zs. zs2. zstep. try reg_as (5912 + dl_As L) (dl_As L + 5912). zstep. zstep. reg_as (dl_As L + 2047 + 703) (dl_As L + 2750).
  assert (DR1 : DREP haI bsegs m1 L s).
  { split; [exact DZ| constructor; try assumption]. }
  clear GA' DZ GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  lazymatch type of FR with rw_cells _ _ _ (CB 24 ?jj :: _) => set (j := jj) in FR end.
  assert (TI1 : TI Σ0 0 s j m1).
  { apply (tinvA_intro RT Σ0 L buf len last lo r me AF CTX m1 s j ENV MU WM); [assumption| exact STK| exact DR1| exact FR]. }
  zstep. br_cases K.
  -
    zstep. zstep. zstep. zstep.
    replace (wz (len + 5)) with (wz (wrap64 (len + 5))) by (apply Z_to_bv_eqm; rewrite wrap64_mod, Z.mod_mod by lia; reflexivity).
    exact (KLO ltac:(lia) F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j m1 TI1).
  -
    exact (KHI ltac:(lia) F fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j m1 TI1).
Qed.

Lemma tfb_b12A : forall Σ c Q X, TK_BT RT Σ0 L buf len last lo r me TD TFB_R2 Σ c Q X -> TK_R RT Σ0 L buf len last lo r me TFB_R1 Σ c Q X.
Proof using CTX.
  intros Σ c Q X K. unfold TK_R. intros F fc. intros until j. intros m TI0. unfold TFB_R1.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  zstep. reg_as (dl_As L + 2047 + 881) (dl_As L + 2928). zstep. zstep.
  eapply K. exact TI0.
Qed.

Lemma tfb_rsA : forall Σ c Q X, TK_IB RT Σ0 L buf len last lo r me TFB_RI1 Σ c Q X -> TK_RS RT Σ0 L buf len last lo r me Σ c Q X.
Proof using CTX.
  intros Σ c Q X K. unfold TK_RS. intros F fc. intros until j. intros m TI0. unfold TFB_RS.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  zstep. zstep.
  eapply K. exact TI0.
Qed.

Lemma tfb_riA : forall rret Σ c Q X, (rret = TFB_RI1 \/ rret = TFB_RI2 \/ rret = TFB_RI3) ->
  (last <> 0 -> TK_FIN RT Σ0 L buf len last lo r me TFB_WIND Σ c Q X) -> (last = 0 -> TK_FIN RT Σ0 L buf len last lo r me TFB_EPI Σ c Q X) ->
  TK_RI RT Σ0 L buf len last lo r me rret Σ c Q X.
Proof using CTX.
  intros rret Σ c Q X HR KW KE. unfold TK_RI. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RLA].
  destruct HR as [-> |[-> | ->]]; unfold TFB_RI1, TFB_RI2, TFB_RI3; zstep; br_cases_s K;
    first [ eapply (KE K); exact TI0 | eapply (KW K); exact TI0 | zstep; eapply (KE K); exact TI0 | zstep; eapply (KW K); exact TI0 ].
Qed.
End PRO.
