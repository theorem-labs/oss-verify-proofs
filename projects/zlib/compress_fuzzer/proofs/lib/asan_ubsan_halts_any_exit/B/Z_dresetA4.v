(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the stack-top bound from main's alignment). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_file4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 50 of its 67 lines of code are new or changed and 485 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import D_rlkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_dresetA Z_dresetA2 Z_dresetA3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma zs_rawA_state : forall (m : mem) S As ni ai ti no ao to p1 p2 msg dt p3 adl resv,
  rw_cells bsegs m S (zs_rawA As ni ai ti no ao to p1 p2 msg dt p3 adl resv) -> rw_cells bsegs m (S + 56) [C8 (wz As)].
Proof.
  intros until resv. intros H. unfold zs_rawA, zs_pub in H. cbn [app] in H.
  lazymatch type of H with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?rest) =>
    change (c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: rest) with ([c1; c2; c3; c4; c5; c6; c7; c8; c9] ++ [c10] ++ rest) in H end.
  apply rw_cells_app in H. destruct H as [_ H]. apply rw_cells_app in H. destruct H as [H _]. cbn [cells_size csize Nat.add app] in H. exact H.
Qed.

Definition lm_keep (L : dlay) (x : Z) : Prop :=
  dl_As L + 212 <= x < dl_As L + 5881 \/ dl_Aw L <= x < dl_Aw L + DS_WIN \/ dl_Ap L <= x < dl_Ap L + 2 * DS_NPREV \/ dl_Ab L <= x < dl_Ab L + DS_PEND.

(* 1.4: the D cells carry five byte lists *)
Lemma DST_LM : forall (m2 m5 : mem) L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4,
  DST haI bsegs m2 L X -> (forall x, lm_keep L x -> m5 (wa x) = m2 (wa x)) ->
  rw_cells bsegs m5 (dl_As L) (dsA_cells L (LM X) k1 k2 k3 k4 k5) -> rw_cells bsegs m5 (dl_As L + 5881) (dsD_cells L (LM X) hd0 hd1 hd2 hd3 hd4) ->
  u8arr bsegs m5 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534)) -> rw_cells bsegs m5 (dl_Ah L + 65534) [C2 (wz 0)] ->
  ds_hash_size X = 32768 -> DST haI bsegs m5 L (LM X).
Proof.
  intros m2 m5 L X k1 k2 k3 k4 k5 hd0 hd1 hd2 hd3 hd4 ST AG GA GD HZ HC EHX. open_DST ST.
  assert (G : forall lo hi, (forall x, lo <= x < hi -> lm_keep L x) -> agree_iv lo hi m2 m5) by (intros lo hi H a Ha; apply AG, H, Ha).
  constructor.
  - exists k1, k2, k3, k4, k5. exact GA.
  - apply (dsB_agree haI bsegs m2 m5 L); [exact GB| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dsC_agree bsegs m2 m5 L); [exact GC| apply G; intros x Hx; unfold lm_keep; lia].
  - exists hd0, hd1, hd2, hd3, hd4. exact GD.
  - apply (dlt_agree bsegs m2 m5 L); [exact Glt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (ddt_agree bsegs m2 m5 L); [exact Gdt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dbt_agree bsegs m2 m5 L); [exact Gbt| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dblc_agree bsegs m2 m5 L); [exact Gblc| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dheap_agree bsegs m2 m5 L); [exact Gheap| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (ddep_agree bsegs m2 m5 L); [exact Gdep| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dwin_agree bsegs m2 m5 L); [exact Gwin| apply G; intros x Hx; unfold lm_keep; lia].
  - apply (dprev_agree bsegs m2 m5 L); [exact Gprev| apply G; intros x Hx; unfold lm_keep; lia].
  - exact (dhead_LM_cleared bsegs m5 L X EHX LENS HZ HC).
  - apply (dpend_agree bsegs m2 m5 L); [exact Gpend| apply G; intros x Hx; unfold lm_keep; lia].
  - destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; unfold LM, clear_hash; dsred; rewrite ?arr_len_fill, ?arr_len_set;
      [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].
  - exact LAY.
Qed.

Section DR2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis TRINIT : tr_init_cpsA RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

End DR2.
