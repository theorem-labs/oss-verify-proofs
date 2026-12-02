(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_fb11.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 201 of its 279 lines of code are new or changed and 1861 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trfbA6.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_fbmid Z_tr_fb8.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel TreeModel FlushBlockModel RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_bkit2 Z_trees_iface Z_trbtA_iface Z_trfbA1.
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
Notation tfb_SL := P.Z_tr_fb8.tfb_SL.
Notation tfb_OL := P.Z_tr_fb8.tfb_OL.
Notation mb_search := P.Z_tr_fbmid.mb_search.

Lemma ltu_neg_true : forall p a, 0 <= a -> a + Z.pos p < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 (Zneg p)) = true.
Proof.
  intros p a Ha Hp. unfold bv_ltu. rewrite (Z_to_bv_eqm (Zneg p) (2^64 - Z.pos p)).
  2:{ rewrite <- (Z.mod_add (Zneg p) 1 (2^64)) by lia. f_equal. }
  rewrite !unsigned_lit by lia. apply Z.ltb_lt. lia.
Qed.

Ltac gA := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with true; [cbv iota| symmetry; apply ltu_neg_true; lia] end.
Ltac gB := zstep; lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with true; [cbv iota| symmetry; apply (proj2 (Bool.negb_true_iff _)); apply ltu_neg_false; lia] end.

Section MB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Definition tfb_mbsA_post (X : deflate_state)
    (x1 sp gp tp x5 x6 x7 x8 x9 x13 x14 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x12,
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 (wz (tfb_mb X)) x16 x17 x18 (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz 0xaafac) fc None m (seg_rom bsegs).

Ltac mb_done mb ACC K :=
  let E := fresh "E" in
  assert (E : tfb_mb _ = mb) by (unfold tfb_mb; apply mb_search; [lia| lia| exact ACC| right; exact K]);
  apply evt_done; unfold tfb_mbsA_post; rewrite E; do 3 eexists; reflexivity.

Lemma tfb_mbsA_w : forall (X : deflate_state) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bsegs m (dl_As L + 2748) (u16s (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39)) -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X) i < 65536) ->
  evt bsegs (tfb_mbsA_post X x1 sp gp tp x5 x6 x7 x8 x9 x13 x14 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz TFB_R3) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros ARR MI MU WM AM HDL. unfold TFB_R3.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (ACC : forall j, 18 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0) by (intros; lia).

  zstep. reg_as (dl_As L + 2047 + 701) (dl_As L + 2748).

  zstep. gA.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 15 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 15 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 15 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 15 ltac:(lia)) as RV.
  zstep. ck3. sl. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 15)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 18 ACC K]; clear RD RV.
  assert (ACC18 : forall j, 18 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 18) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC18 into ACC.

  zstep. gB.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 1 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 1 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 1 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 1 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 1)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 17 ACC K]; clear RD RV.
  assert (ACC17 : forall j, 17 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 17) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC17 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 14 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 14 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 14 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 14 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 14)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 16 ACC K]; clear RD RV.
  assert (ACC16 : forall j, 16 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 16) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC16 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 2 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 2 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 2 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 2 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 2)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 15 ACC K]; clear RD RV.
  assert (ACC15 : forall j, 15 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 15) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC15 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 13 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 13 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 13 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 13 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 13)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 14 ACC K]; clear RD RV.
  assert (ACC14 : forall j, 14 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 14) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC14 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 3 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 3 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 3 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 3 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 3)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 13 ACC K]; clear RD RV.
  assert (ACC13 : forall j, 13 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 13) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC13 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 12 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 12 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 12 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 12 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 12)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 12 ACC K]; clear RD RV.
  assert (ACC12 : forall j, 12 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 12) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC12 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 4 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 4 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 4 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 4 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 4)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 11 ACC K]; clear RD RV.
  assert (ACC11 : forall j, 11 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 11) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC11 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 11 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 11 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 11 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 11 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 11)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 10 ACC K]; clear RD RV.
  assert (ACC10 : forall j, 10 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 10) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC10 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 5 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 5 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 5 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 5 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 5)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 9 ACC K]; clear RD RV.
  assert (ACC9 : forall j, 9 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 9) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC9 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 10 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 10 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 10 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 10 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 10)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 8 ACC K]; clear RD RV.
  assert (ACC8 : forall j, 8 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 8) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC8 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 6 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 6 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 6 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 6 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 6)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 7 ACC K]; clear RD RV.
  assert (ACC7 : forall j, 7 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 7) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC7 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 9 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 9 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 9 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 9 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 9)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 6 ACC K]; clear RD RV.
  assert (ACC6 : forall j, 6 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 6) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC6 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 7 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 7 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 7 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 7 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 7)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 5 ACC K]; clear RD RV.
  assert (ACC5 : forall j, 5 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 5) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC5 into ACC.

  zstep. gN.
  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 8 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 8 + 1))) ARR (avct_nth_dl (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39 8 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 8 ltac:(lia)) as RV.
  zstep. ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 8)) by lia. zstep. br_cases K; [| zs2; zstep; mb_done 4 ACC K]; clear RD RV.
  assert (ACC4 : forall j, 4 - 1 < j <= 18 -> Len X TB (arr_get bl_order_a j) = 0)
    by (intros j Hj; destruct (Z.eq_dec j 4) as [->|]; [exact K| apply ACC; lia]). clear ACC K. rename ACC4 into ACC.

  pose proof (u16arr_read bsegs m (dl_As L + 2748) (avct (ds_bl_tree_fc X) (ds_bl_tree_dl X) 39) (2 * 0 + 1) _ (wa (dl_As L + 2748 + 2 * (2 * 0 + 1))) ARR (avct_nth_dl _ _ 39 0 ltac:(lia)) ltac:(lia) eq_refl) as RD.
  pose proof (HDL 0 ltac:(lia)) as RV.
  ck3. slT. zs2. rewrite (zx16_small (arr_get (ds_bl_tree_dl X) 0)) by lia. zs2. zs2.

  destruct (Z.eq_dec (arr_get (ds_bl_tree_dl X) 0) 0) as [K|K].
  - rewrite K. change (Z.lxor (Z.b2z (0 <? 1)) 3) with 2.
    assert (E : tfb_mb X = 2) by (unfold tfb_mb; apply mb_search; [lia| lia| intros j Hj; destruct (Z.eq_dec j 3) as [->|]; [exact K| apply ACC; lia]| left; reflexivity]).
    apply evt_done. unfold tfb_mbsA_post. rewrite E. do 3 eexists. reflexivity.
  - replace (arr_get (ds_bl_tree_dl X) 0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.lxor (Z.b2z false) 3) with 3.
    mb_done 3 ACC K.
Qed.
End MB.

Section OPT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 65536) (rt_live RT Σ).

Definition tfb_optA_post (X5 : deflate_state) (mb : Z)
    (x1 sp gp tp x5 x6 x7 x9 x14 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x13 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) x9 x10 (wz (tfb_SL (tfb_X6 X5 mb))) (wz (tfb_OL (tfb_X6 X5 mb))) x13 x14 (wz mb) x16 x17
                  (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_DEC) fc None m' (seg_rom bsegs)
    /\ munch [(dl_As L + 5912, dl_As L + 5920)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ dsD bsegs m' L (tfb_X6 X5 mb).

Lemma tfb_optA_w : forall (X5 : deflate_state) (mb : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  dsA bsegs m L X5 -> dsD bsegs m L X5 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  0 <= ds_opt_len X5 < 2^63 -> 0 <= ds_static_len X5 < 2^63 -> 0 <= ds_strategy X5 <= 4 -> 0 <= mb <= 18 ->
  evt bsegs (tfb_optA_post X5 mb x1 sp gp tp x5 x6 x7 x9 x14 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 (wz mb) x16 x17
               (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0xaafac) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY.
  intros until m. intros GA GD MI MU WM AM Rol Rsl Rst Rmb.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (munch_refl [(dl_As L + 5912, dl_As L + 5920)] m) as MUo. pose proof (wmono_refl bsegs m) as WMo.
  open_A GA. open_D GD.
  assert (SHR : forall x, 0 <= x < 2^63 + 200 -> 0 <= Z.shiftr x 3 < 2^63).
  { intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  assert (E6o : ds_opt_len (tfb_X6 X5 mb) = mb * 2 + mb + ds_opt_len X5 + 17).
  { unfold tfb_X6. rewrite RefFlushBlk13.ds_opt_len_set_opt_len, wrap64_id by lia. lia. }
  assert (ESL : tfb_SL (tfb_X6 X5 mb) = Z.shiftr (ds_static_len X5 + 10) 3).
  { unfold P.Z_tr_fb8.tfb_SL. change (ds_static_len (tfb_X6 X5 mb)) with (ds_static_len X5). rewrite wrap64_id by lia. f_equal. lia. }
  assert (EOLb : Z.shiftr (wrap64 (ds_opt_len (tfb_X6 X5 mb) + 3 + 7)) 3 = Z.shiftr (mb * 2 + mb + ds_opt_len X5 + 27) 3).
  { rewrite E6o, wrap64_id by lia. f_equal. lia. }
  pose proof (SHR (ds_static_len X5 + 10) ltac:(lia)) as RSLb. pose proof (SHR (mb * 2 + mb + ds_opt_len X5 + 27) ltac:(lia)) as ROLb.

  ck3. slT. zs2. shl_norm. zs. zstep. zs2. zs2. zs2.

  zstep. zstep. zstep. zstep. slT.

  zs. zs2. zs2. zs2. zs2.

  replace (Z.shiftr (ds_opt_len X5 + (mb * 2 + mb + 17) + 10) 3) with (Z.shiftr (mb * 2 + mb + ds_opt_len X5 + 27) 3) by (f_equal; lia).
  set (SLb := Z.shiftr (ds_static_len X5 + 10) 3) in *. set (OLb := Z.shiftr (mb * 2 + mb + ds_opt_len X5 + 27) 3) in *.
  zstep. br_cases K.
  -
    zstep.
    apply evt_done. unfold tfb_optA_post. rewrite ESL. unfold P.Z_tr_fb8.tfb_OL. rewrite EOLb, ESL. fold SLb OLb.
    rewrite (proj2 (Z.leb_le SLb OLb)) by lia. cbn [orb]. do 3 eexists.
    split; [reflexivity|]. split; [exact MUo|]. split; [exact WMo|]. split; [eassumption|].
    exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
  -
    zstep. ck3. sl. zs. zstep. zstep. br_cases K2.
    +
      apply evt_done. unfold tfb_optA_post. rewrite ESL. unfold P.Z_tr_fb8.tfb_OL. rewrite EOLb, ESL. fold SLb OLb.
      rewrite (proj2 (Z.leb_gt SLb OLb)) by lia. change (ds_strategy (tfb_X6 X5 mb)) with (ds_strategy X5). unfold Z_FIXED.
      rewrite (proj2 (Z.eqb_neq _ _) K2). cbn [orb]. do 3 eexists.
      split; [reflexivity|]. split; [exact MUo|]. split; [exact WMo|]. split; [eassumption|].
      exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
    + zstep.
      apply evt_done. unfold tfb_optA_post. rewrite ESL. unfold P.Z_tr_fb8.tfb_OL. rewrite EOLb, ESL. fold SLb OLb.
      change (ds_strategy (tfb_X6 X5 mb)) with (ds_strategy X5). unfold Z_FIXED.
      rewrite (proj2 (Z.eqb_eq _ _) K2), Bool.orb_true_r. do 3 eexists.
      split; [reflexivity|]. split; [exact MUo|]. split; [exact WMo|]. split; [eassumption|].
      exists hD0, hD1, hD2, hD3, hD4. unfold dsD_cells. rewrite E6o. close_cells GD.
Qed.
End OPT.

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_mbA : forall Σ c Q X5 X6 mb,
  (forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 16) -> (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X5) i < 65536) ->
  0 <= ds_opt_len X5 < 2 ^ 63 -> 0 <= ds_static_len X5 < 2 ^ 63 -> 0 <= ds_strategy X5 <= 4 ->
  mb = tfb_mb X5 -> X6 = tfb_X6 X5 mb ->
  TK_DEC RT Σ0 L buf len last lo r me Σ c Q mb (tfb_SL X6) (tfb_OL X6) X6 -> TK_R RT Σ0 L buf len last lo r me TFB_R3 Σ c Q X5.
Proof using AF CTX.
  intros Σ c Q X5 X6 mb RBd RBn Rol Rsl Rst Emb E6 K. unfold TK_R. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ BEL' _ _ LV _ _ _ _ BOK RL RLA]. below_openA BEL'.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  assert (Rmb : 0 <= mb <= 18) by (rewrite Emb; unfold tfb_mb; pose proof (build_bl_tree_loop_range 17 X5 18 ltac:(lia)); lia).
  destruct DR as [DZ ST]. lay_openA LAY. pose proof (la_Ss _ _ LAY) as SPs. unfold apart in SPs.
  open_DST ST.
  assert (SUB : sub_fp (Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X5 j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  pose proof Gbt as Gbt'. unfold dbt, u16arr in Gbt'.
  eapply evt_cut; [eapply (tfb_mbsA_w RT AF Σ L LAY0 INs INb X5 m); [exact Gbt'| exact (de_mi _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM| exact RBn]|].
  intros ms' (y10 & y11 & y12 & ->). clear Gbt'. rewrite <- Emb.
  eapply evt_cut; [eapply (tfb_optA_w RT AF Σ L LAY0 INs INb X5 mb m); [exact GA| exact GD| exact (de_mi _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM
                                                                        | exact Rol| exact Rsl| exact Rst| exact Rmb]|].
  intros ms2 (z10 & z13 & m' & -> & MUo & WMo & MI' & GD'). clear GD.
  rewrite <- E6. eapply K.
  assert (SUBo : sub_fp [(dl_As L + 5912, dl_As L + 5920)] (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X5 j m m' X6 j TI0 (munch_weaken _ _ _ _ SUBo MUo) WMo MI').
  - exact (stk_wmono' m m' _ _ (de_stk _ _ _ _ _ _ ENV) WMo).
  - tr_groupsA MUo. rewrite E6. split.
    + change (ds_strm (tfb_X6 X5 mb)) with (ds_strm X5). exact DZ.
    + constructor; [exact GA| exact GB| exact GC| exact GD'| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY0].
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; assumption.
  - exact (rw_cells_transport bsegs _ m m' _ _ FR MUo WMo ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)).
Qed.
End STAGE.

