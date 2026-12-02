(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bits.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 82 of its 108 lines of code are new or changed and 54 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trfbitsA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Lemma b0h_w : forall X, 0 <= X < 2^16 -> bv_unsigned (Z_to_bv 64 X) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.
Lemma b0h_land : forall X, 0 <= X < 2^16 -> bv_unsigned (Z_to_bv 64 X) mod 2^8 = wrap8 (Z.land X 255) mod 2^8.
Proof.
  intros X HX. rewrite unsigned_lit by lia. rewrite !wrap8_mod by lia. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.mod_mod by lia. reflexivity.
Qed.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Section TFB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma tr_flush_bits_specA : tr_flush_bits_stmtA RT.
Proof using AF.
  unfold tr_flush_bits_stmtA. intros until m. intros ST MI CC HA LOW LV STK LO TOP BI ROOM ->. unfold ZA_TR_FLUSH_BITS, ZA_TRFBITS_STACK in *.
  destruct BI as (RBV & RBB & RPD). unfold tr_flush_bits in ROOM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MUf.
  open_DST ST. lay_openA LAY. pose proof (ln_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ HA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INb Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  open_D GD. open_A GA. open_pend Gpend.
  carve_frame 16%nat STK.

  zstep. zstep. zstep. zstep. zstep. clear G1. zstep. zstep. clear G2.
  zstep. zstep. ck3. sl. zs. zstep. zstep. zstep.

  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    zstep. zstep. if_cases K2; zify_cond K2; rewrite ?signed_wz in K2 by lia.
    +

      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.

      apply evt_done. unfold tr_flush_bits_postA. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      unfold tr_flush_bits. rewrite bi_flush_eq0 by lia. rewrite upd4_self. tr_groupsA MUf.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY].
    +
      rewrite bi_flush_eq8, upd4_pending in ROOM by lia.
      ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
      zstep. zstep. zstep. zstep. zstep.

      ck3. zstep. rewrite zx16_small by lia. sl.

      pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (ds_bi_buf s)) ltac:(apply b0h_w; lia).
      rd_c2 GD 55%nat 1. zstep. rewrite (bv8_small (Z.shiftr (ds_bi_buf s) 8)) by (apply shr8_small; lia).

      zstep. zstep. sl. zs. zstep. zstep. sl. zstep.

      zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
      apply evt_done. unfold tr_flush_bits_postA. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
      unfold tr_flush_bits. rewrite bi_flush_eq8 by lia. tr_groupsA MUf.
      constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                   | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpend, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
  -
    rewrite bi_flush_eq16, upd4_pending in ROOM by lia.
    ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
    zstep. zstep. zstep. zstep. zstep.

    ck3. zstep. rewrite zx16_small by lia. sl.
    pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255)) ltac:(apply b0h_land; lia).
    zstep. zstep. zstep. zstep. zstep.

    ck3. rd_c2 GD 55%nat 1. zstep. sl. zstep.

    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (ds_bi_buf s)) 8)) ltac:(apply b1_val; lia).
    zstep. zstep. zstep. if_true. zstep.

    zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
    apply evt_done. unfold tr_flush_bits_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    unfold tr_flush_bits. rewrite bi_flush_eq16 by lia. tr_groupsA MUf.
    constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                 | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpend, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY].

Qed.
End TFB.
