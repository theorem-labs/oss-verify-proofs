(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas iin_of_comprG, uncompr_splitG and uncompr_joinG, which no proof uses,
   are taken out; files that nothing here uses are no longer loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Stdio ZHarness.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import F_fwritex Z_ikit Z_infl_defs Z_infl_defs2 Z_updwin Zlib_iface Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.MallocP Require Import RMalloc_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma arr_get_of_list_nth' : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make. rewrite Z.sub_0_r.
  destruct (Z.ltb_spec i (0 + zlength l)).
  - destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (zlength l)); [|lia]. reflexivity.
  - cbn [andb]. rewrite Bool.andb_false_r. symmetry. apply nth_overflow. unfold zlength in *. lia.
Qed.

Lemma av8_of_list : forall l, av8 (arr_of_list l) (zlength l) = to_bytes l.
Proof.
  intros l. apply list_ext_nth.
  - rewrite av8_length. unfold to_bytes, zlength. rewrite length_map. lia.
  - intros k Hk. rewrite av8_length in Hk. unfold to_bytes.
    replace k with (Z.to_nat (Z.of_nat k)) by lia. rewrite (av8_nth _ (zlength l) (Z.of_nat k)) by (unfold zlength in *; lia).
    rewrite Nat2Z.id. rewrite arr_get_of_list_nth' by lia. rewrite Nat2Z.id.
    rewrite nth_error_map. destruct (nth_error l k) as [v|] eqn:E.
    + cbn [option_map]. f_equal. f_equal. exact (nth_error_nth l k 0 E).
    + exfalso. apply nth_error_None in E. unfold zlength in Hk. lia.
Qed.

Lemma upd_nat_app' : forall (pre post : list Z) x b, upd_nat (pre ++ x :: post) (length pre) b = pre ++ b :: post.
Proof. induction pre as [|a pre IH]; intros post x b; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma zstore_split' : forall (bs pre post : list Z), (length bs <= length post)%nat ->
  zstore (pre ++ post) (Z.of_nat (length pre)) bs = pre ++ bs ++ skipn (length bs) post.
Proof.
  induction bs as [|b bs IH]; intros pre post HL; cbn; [reflexivity|].
  destruct post as [|x post]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. replace (Z.of_nat (length pre) <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Nat2Z.id, upd_nat_app'.
  replace (pre ++ b :: post) with ((pre ++ [b]) ++ post) by (rewrite <- app_assoc; reflexivity).
  replace (Z.of_nat (length pre) + 1) with (Z.of_nat (length (pre ++ [b]))) by (rewrite length_app; cbn; lia).
  rewrite IH by lia. rewrite <- app_assoc. reflexivity.
Qed.
Lemma zstore_at' : forall out o bs, 0 <= o -> (Z.to_nat o + length bs <= length out)%nat ->
  zstore out o bs = firstn (Z.to_nat o) out ++ bs ++ skipn (length bs) (skipn (Z.to_nat o) out).
Proof.
  intros out o bs Ho HL.
  pose proof (zstore_split' bs (firstn (Z.to_nat o) out) (skipn (Z.to_nat o) out) ltac:(rewrite length_skipn; lia)) as E.
  rewrite firstn_skipn, length_firstn, Nat.min_l, Z2Nat.id in E by lia. exact E.
Qed.

#[local] Transparent iout_bytes.
