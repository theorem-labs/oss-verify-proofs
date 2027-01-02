(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_fprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 70 of its 88 lines of code are new or changed and 1058 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure2 Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_updwin.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_updwA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Notation il_setw := Z_updwin.il_setw.
Notation s_fresh := Z_updwin.s_fresh.

Definition ZA_UPDW_STACK : Z := 0x10070.
Definition updw_W (L : ilay) (Aw : Z) : list (Z * Z) := [(il_As L, il_As L + ZI_SIZE); (Aw, Aw + ZI_WIN)].

Section Stmt.
Variable RT : rt_sig.

Definition updatewindow_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : ilay) (s : inflate_state) (c : icall) (src : arr) (put copy E lo : Z),
  fdfs_only PMc -> mat_stable PMc -> tp = wz TP_A ->
  a0 = wz (il_S L) -> a1 = wz E -> a2 = wz copy ->
  IREP haII bsegs m L s c -> ienvA RT Σ m L s (bv_unsigned sp) lo -> lo + ZA_UPDW_STACK <= bv_unsigned sp ->
  Z.of_nat (length (rt_live RT Σ)) + 1 <= LIVE_MAX -> mcost ZI_WIN <= rt_credit RT Σ ->
  (exists ras, In (ZA_UPDW_RA :: ras) SITE_TRACES /\ za_chain m sp s0 ras) ->
  is_wbits s = 15 -> 0 <= copy <= 1 -> (is_wsize s <> 0 -> is_wsize s = 32768) -> 0 <= uw_wnext0 s < 32768 -> 0 <= uw_whave0 s <= 32768 ->
  bytes_at bsegs m (E - copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  (exists p k, In (p, k) (rt_live RT Σ) /\ ~ In (p, k) (ichunks L s) /\ p <= E - copy /\ E <= p + k) ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_UPDATEWINDOW m)))
    (fun cf => exists (Σ' : rts RT) (Aw : Z) (sw : inflate_state),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) m' ms
            /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
            /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (updw_W L Aw) m m'
            /\ IREP haII bsegs m' (il_setw L Aw) (updw_core sw src put copy) c) cf
       /\ match is_window_blk s with
          | Some _ => Aw = il_Aw L /\ sw = s /\ rt_live RT Σ' = rt_live RT Σ
          | None => (exists junk, Z.of_nat (length junk) = ZI_WIN /\ sw = s_fresh s 6%N junk) /\ rt_live RT Σ' = (Aw, ZI_WIN) :: rt_live RT Σ
          end
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_credit RT Σ - match is_window_blk s with Some _ => 0 | None => mcost ZI_WIN end <= rt_credit RT Σ').
End Stmt.

Lemma win_after_memcpy : forall (m4 m5 : mem) Aw (w src : arr) (put copy wn : Z),
  u8arr bsegs m4 Aw (av8 w 32768) -> 32768 <= arr_len w -> 0 <= wn -> 0 <= copy -> wn + copy <= 32768 ->
  agree_iv Aw (Aw + wn) m4 m5 -> agree_iv (Aw + wn + copy) (Aw + 32768) m4 m5 -> wmono bsegs m4 m5 ->
  bytes_at bsegs m5 (Aw + wn) (map (Z_to_bv 8) (arr_slice src (put - copy) copy)) ->
  u8arr bsegs m5 Aw (av8 (arr_blit w wn src (put - copy) copy) 32768).
Proof.
  intros m4 m5 Aw w src put copy wn GW LW Hwn Hc Hle AG1 AG3 WM SRC.
  pose proof (av8_length w 32768) as LA.
  destruct (u8arr_split3 bsegs m4 _ _ (Z.to_nat wn) (Z.to_nat copy) GW ltac:(rewrite av8_length; lia)) as (W1 & WC & W3).
  replace (Z.of_nat (Z.to_nat wn)) with wn in WC, W3 by lia. replace (Z.of_nat (Z.to_nat copy)) with copy in W3 by lia.
  rewrite <- (av8_blit w src wn (put - copy) copy 32768) by lia.
  apply (u8arr_join3k bsegs m5 Aw _ _ _ (Z.to_nat wn) (Z.to_nat copy)); [rewrite length_firstn, av8_length; lia| | |].
  - apply (u8arr_agree bsegs m4 m5 _ _ W1). rewrite length_firstn, av8_length. replace (Z.of_nat (Init.Nat.min (Z.to_nat wn) (Z.to_nat 32768))) with wn by lia. exact AG1.
  - replace (Z.of_nat (Z.to_nat wn)) with wn by lia. split.
    + split; [cbn [cells_wf cell_wf]; split; [| exact I]; rewrite length_map; unfold arr_slice; rewrite arr_slice_nat_length; lia|].
      cbn [cells_bytes cbytes]. rewrite app_nil_r. exact SRC.
    + apply (wr_at_wmono' m4 m5); [| exact WM]. replace (Z.of_nat (cells_size [CB (Z.to_nat copy) (map (Z_to_bv 8) (arr_slice src (put - copy) copy))])) with copy by (cbn; lia).
      exact (rw_cells_wr_at bsegs m4 _ _ copy WC ltac:(cbn; lia)).
  - replace (Z.of_nat (Z.to_nat wn)) with wn by lia. replace (Z.of_nat (Z.to_nat copy)) with copy by lia.
    apply (u8arr_agree bsegs m4 m5 _ _ W3). rewrite length_skipn, av8_length. replace (Aw + wn + copy + Z.of_nat (Z.to_nat 32768 - (Z.to_nat wn + Z.to_nat copy))) with (Aw + 32768) by lia. exact AG3.
Qed.

Lemma sA_explicit : forall s, is_wbits s = 15 -> (is_wsize s <> 0 -> is_wsize s = 32768) ->
  sA s = iset_whave (iset_wnext (iset_wsize s 32768) (uw_wnext0 s)) (uw_whave0 s).
Proof.
  intros s Hwb Hws. unfold sA, uw_wnext0, uw_whave0. destruct (Z.eqb_spec (is_wsize s) 0) as [E0|NE0].
  - rewrite Hwb. change (shl32 1 15) with 32768. reflexivity.
  - rewrite <- (Hws NE0). destruct s; reflexivity.
Qed.

Section UPDW2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MALLOC : malloc_contract RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Lemma in_split_other : forall {A} (x y : A) (l l1 l2 : list A), l = l1 ++ x :: l2 -> In y l -> y <> x -> In y (l1 ++ l2).
Proof.
  intros A x y l l1 l2 -> H NE. apply in_app_or in H. apply in_or_app. destruct H as [H|[H|H]]; [left; exact H| exfalso; exact (NE (eq_sym H))| right; exact H].
Qed.

End UPDW2.
