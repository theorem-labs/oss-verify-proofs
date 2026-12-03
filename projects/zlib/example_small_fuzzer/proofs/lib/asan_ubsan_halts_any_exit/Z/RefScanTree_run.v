
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DSLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefTreesApi.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefTreesApi.TreeMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require SendModel.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ScanModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateLz.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.Trees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Walk.
Variable S : Z.
Variable p : ds_ptrs.
Variable ds : deflate_state.
Variable t : tree_id.
Variable mc : Z.
Local Notation T := (S + toff t).
Hypothesis HL : tree_lens ds.
(* [comment removed for export] *)
Hypothesis HtB : t <> TB.
(* [comment removed for export] *)
Hypothesis Hmc : 0 <= mc /\ mc + 1 < tsize t.
(* [comment removed for export] *)
Hypothesis Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15.
(* [comment removed for export] *)
Hypothesis Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536.
Hypothesis Hbl : forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc ds) i < 65536.

(* [comment removed for export] *)
Definition SG : deflate_state := set_Len ds t (mc + 1) 65535.

(* [comment removed for export] *)
Definition LF : franges := [(S + toff t + 4 * (mc + 1) + 2, 2); (S + 2748, 156)].

Let Ht : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
Let HlenD : arr_len (tree_dl ds t) = tsize t := tree_lens_dl ds t HL.
Let HlenB : arr_len (ds_bl_tree_fc ds) = 39 := proj1 (proj2 (proj2 (proj2 (proj2 HL)))).

Lemma Ht2 : toff t + 4 * tsize t <= 2748.
Proof. clear -HtB. destruct t; cbn; [lia | lia | congruence]. Qed.

Lemma SG_len_dl : forall t', arr_len (tree_dl SG t') = tsize t'.
Proof. intros t'. unfold SG. rewrite tree_dl_len_set_Len. apply tree_lens_dl. exact HL. Qed.

Lemma SG_Len : forall i, Len SG t i = if mc + 1 =? i then 65535 else Len ds t i.
Proof.
  intros i. unfold SG. rewrite Len_set_Len by (rewrite HlenD; lia).
  destruct (mc + 1 =? i); reflexivity.
Qed.

Lemma SG_dl_range : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl SG t) i < 65536.
Proof.
  intros i Hi. change (arr_get (tree_dl SG t) i) with (Len SG t i). rewrite SG_Len.
  destruct (mc + 1 =? i); [lia|]. unfold Len. apply Hdl. exact Hi.
Qed.

Lemma SG_lens : tree_lens SG.
Proof.
  unfold SG, set_Len, set_Dad. apply tree_lens_set_dl; [exact HL|]. rewrite arr_len_set. exact HlenD.
Qed.

Lemma SG_bl : ds_bl_tree_fc SG = ds_bl_tree_fc ds.
Proof. unfold SG, set_Len, set_Dad. destruct t; reflexivity. Qed.

Lemma sbf_lens : forall b, arr_len b = 39 -> tree_lens (set_bl_tree_fc SG b).
Proof. intros b Hb. exact (tree_lens_set_fc SG TB b SG_lens Hb). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stF (b : arr) (f : nat) (x : Z) : Z :=
  match f with 0%nat => pb (tree_dl SG t) x | _ => pb b x end.
Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 600); (35%nat, 600); (37%nat, 65536);
   (38%nat, 200); (39%nat, 200); (40%nat, 10); (41%nat, 65536); (42%nat, 65536)].
(* [comment removed for export] *)
Definition VBp : bounds := VB ++ [(36%nat, 65536)].

Local Ltac nf :=
  cbn [stF];
  repeat match goal with H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H end.

Local Ltac open_cregs H :=
  let H' := fresh "CR'" in pose proof H as H';
  destruct H' as (P10 & P29 & P17 & P30 & P31 & P1).

(* [comment removed for export] *)
Local Ltac len_fact i V :=
  assert (V : pb (tree_dl SG t) i = Len SG t i)
    by (unfold Len; apply (pb_get (tree_dl SG t)); [intros q Hq; apply SG_dl_range; rewrite SG_len_dl in Hq; exact Hq | rewrite SG_len_dl; lia]).

Local Ltac bl_fact b i V :=
  assert (V : pb b i = arr_get b i)
    by (apply (pb_get b); [intros q Hq; match goal with R : forall j, 0 <= j < 39 -> _ |- _ => apply R; lia end | lia]).


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition SL (b : arr) (n pl c k mx mn : Z) : arr :=
  ds_bl_tree_fc (scan_tree_loop (Z.to_nat (mc + 1 - n)) (set_bl_tree_fc SG b) t mc n pl c k mx mn).

Lemma SL_step : forall b n pl c k mx mn, 0 <= n <= mc ->
  SL b n pl c k mx mn =
    let nl := Len SG t (n + 1) in
    if (k + 1 <? mx) && (c =? nl) then SL b (n + 1) pl nl (k + 1) mx mn
    else let '(mx', mn') := tree_counts c nl in SL (st_upd mn b c pl (k + 1)) (n + 1) c nl 0 mx' mn'.
Proof.
  intros b n pl c k mx mn Hn. unfold SL.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite scan_loop_S. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  destruct ((k + 1 <? mx) && (c =? Len SG t (n + 1))); [reflexivity|].
  destruct (tree_counts c (Len SG t (n + 1))); reflexivity.
Qed.

Lemma SL_end : forall b pl c k mx mn, SL b (mc + 1) pl c k mx mn = b.
Proof.
  intros. unfold SL. replace (Z.to_nat (mc + 1 - (mc + 1))) with 0%nat by lia.
  rewrite scan_loop_0. apply sbf_get.
Qed.

Definition BND (n pl c k mx mn : Z) : Prop :=
  (pl = -1 \/ 0 <= pl <= 15) /\ 0 <= c < 65536 /\ (n <= mc -> c <= 15)
  /\ 0 <= k < mx /\ (mx = 138 \/ mx = 6 \/ mx = 7) /\ (mn = 3 \/ mn = 4).

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).
Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).

Lemma nl_facts : forall n, 0 <= n <= mc ->
  0 <= Len SG t (n + 1) < 65536 /\ (n + 1 <= mc -> Len SG t (n + 1) <= 15).
Proof.
  intros n Hn. split.
  - pose proof (SG_dl_range (n + 1) ltac:(lia)) as X. unfold Len. exact X.
  - intros Hle. rewrite SG_Len. replace (mc + 1 =? n + 1) with false by (symmetry; apply Z.eqb_neq; lia).
    apply (proj2 (Hlen (n + 1) ltac:(lia))).
Qed.

End Walk.
