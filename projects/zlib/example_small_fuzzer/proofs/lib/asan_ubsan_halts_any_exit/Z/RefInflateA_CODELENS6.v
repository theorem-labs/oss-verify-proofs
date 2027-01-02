(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS4.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_CODELENS5.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DSLayout.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.DSLayout.ItableRod.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateCalleeSpec.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateCalleeSpec.ItableCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ZSeqExecP.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ZSeqExecP.BvAux.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateRel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateInit1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_DIST1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateArmLib3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateA_FLAGS.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_LENLENS2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS4.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateA_CODELENS5.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Ltac inl_tac := cbn; repeat (first [left; reflexivity | right]).

Definition pat4 (len : Z) : Z := Z.lor (Z.lor (Z.lor len (len * 2 ^ 16)) (len * 2 ^ 32)) (len * 2 ^ 48).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fill_S_snoc : forall j lens i v, fill (S j) lens i v = arr_set (fill j lens i v) (i + Z.of_nat j) v.
Proof.
  induction j as [|j IH]; intros lens i v.
  - cbn. rewrite Z.add_0_r. reflexivity.
  - change (fill (S (S j)) lens i v) with (fill (S j) (arr_set lens i v) (i + 1) v). rewrite IH.
    change (fill (S j) lens i v) with (fill j (arr_set lens i v) (i + 1) v). f_equal. rewrite Nat2Z.inj_succ. lia.
Qed.

(* [comment removed for export] *)
Definition fst_j (s : inflate_state) (len : Z) (j : nat) : inflate_state :=
  iset_lens s (fill j (is_lens s) (is_have s) len).

Lemma fst_j_O : forall s len, fst_j s len O = iset_lens s (is_lens s).
Proof. reflexivity. Qed.
Lemma iset_lens_same : forall s, iset_lens s (is_lens s) = s.
Proof. intros s. destruct s; reflexivity. Qed.
Lemma fst_j_facts : forall s len j,
  is_have (fst_j s len j) = is_have s /\ is_mode (fst_j s len j) = is_mode s /\ is_window (fst_j s len j) = is_window s
  /\ is_window_blk (fst_j s len j) = is_window_blk s /\ is_wsize (fst_j s len j) = is_wsize s /\ is_lens (fst_j s len j) = fill j (is_lens s) (is_have s) len
  /\ is_nlen (fst_j s len j) = is_nlen s /\ is_ndist (fst_j s len j) = is_ndist s /\ is_self_blk (fst_j s len j) = is_self_blk s /\ is_wbits (fst_j s len j) = is_wbits s.
Proof. intros. repeat split; reflexivity. Qed.
Lemma fst_j_S : forall s len j, fst_j s len (S j) = iset_lens (fst_j s len j) (arr_set (is_lens (fst_j s len j)) (is_have s + Z.of_nat j) len).
Proof. intros s len j. unfold fst_j. rewrite fill_S_snoc. destruct s; reflexivity. Qed.

Lemma fst_j_iwf : forall s len j, 0 <= len < 2 ^ 16 -> iwf s -> iwf (fst_j s len j).
Proof.
  intros s len j Hl Hwf. induction j as [|j IH].
  - unfold fst_j. cbn [fill]. rewrite iset_lens_same. exact Hwf.
  - rewrite fst_j_S. pose proof (iwf_x _ IH) as X. unfold iwfx in X.
    destruct X as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Xll & _ & _ & Xlb & _).
    apply iwf_set_lens; [rewrite arr_len_set; exact Xll | | exact IH].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Hl | apply Xlb; exact Hi].
Qed.

(* [comment removed for export] *)
Lemma cl_rep_fst : forall s copy len, 0 <= is_have s -> 0 <= copy -> is_have s + copy < 2 ^ 32 -> 0 <= len < 2 ^ 16 ->
  cl_rep s copy len = iset_have (fst_j s len (Z.to_nat copy)) (is_have s + copy).
Proof.
  intros s copy len Hh Hc Hhc Hl. rewrite cl_rep_fill by assumption. unfold fst_j. rewrite (wrap16_id len) by exact Hl. reflexivity.
Qed.

Section ArmCL6.

  (* [comment removed for export] *)
  Lemma zx2_lit : forall h, 0 <= h < 2 ^ 30 ->
    (h * 2 ^ 32 + 8589934592) / 2 ^ 31 = (h + 2) * 2 /\ (h * 2 ^ 32 + 12884901888) / 2 ^ 31 = (h + 3) * 2
    /\ (h * 2 ^ 32 + 17179869184) / 2 ^ 31 = (h + 4) * 2 /\ (h * 2 ^ 32 + 21474836480) / 2 ^ 31 = (h + 5) * 2.
  Proof. intros h Hh. change (2 ^ 32) with 4294967296. change (2 ^ 31) with 2147483648. change (2 ^ 30) with 1073741824 in Hh. Z.to_euclidean_division_equations; lia. Qed.

  Lemma land_2_eq : forall n, Z.land n 2 = n mod 4 - n mod 2.
  Proof.
    intros n.
    assert (H3 : Z.land n 3 = n mod 4) by (change 3 with (Z.ones 2); rewrite Z.land_ones by lia; reflexivity).
    assert (H1 : Z.land n 1 = n mod 2) by (change 1 with (Z.ones 1); rewrite Z.land_ones by lia; reflexivity).
    assert (D : Z.land (Z.land n 2) (Z.land n 1) = 0).
    { apply Z.bits_inj'. intros k Hk. rewrite !Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec k 0) as [->|K0]; [cbn; rewrite Bool.andb_false_r; reflexivity|].
      destruct (Z.eq_dec k 1) as [->|K1]; [cbn; rewrite !Bool.andb_false_r; reflexivity|].
      replace (Z.testbit 2 k) with false; [rewrite Bool.andb_false_r; reflexivity|].
      symmetry. change 2 with (2 ^ 1). apply Z.pow2_bits_false. lia. }
    assert (E : Z.land n 3 = Z.land n 2 + Z.land n 1).
    { change 3 with (Z.lor 2 1). rewrite Z.land_lor_distr_r. rewrite (lor_lxor_disj _ _ D). symmetry. apply Z.add_nocarry_lxor. exact D. }
    lia.
  Qed.
End ArmCL6.
