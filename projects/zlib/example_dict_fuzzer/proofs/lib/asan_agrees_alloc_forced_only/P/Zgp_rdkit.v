(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_defl_iface Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz ZChkAdl AdlerModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma fst_pr : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.

Lemma arr_get_of_list_nth' : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make. rewrite Z.sub_0_r.
  destruct (Z.ltb_spec i (0 + zlength l)).
  - destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (zlength l)); [|lia]. reflexivity.
  - cbn [andb]. rewrite Bool.andb_false_r. symmetry. apply nth_overflow. unfold zlength in *. lia.
Qed.

Lemma arr_slice_of_list : forall l i n, 0 <= i -> 0 <= n -> i + n <= zlength l ->
  arr_slice (arr_of_list l) i n = firstn (Z.to_nat n) (skipn (Z.to_nat i) l).
Proof.
  intros l i n Hi Hn Hin. unfold zlength in Hin. apply (nth_ext _ _ 0 0).
  - rewrite arr_slice_length', length_firstn, length_skipn. lia.
  - intros k Hk. rewrite arr_slice_length' in Hk. unfold arr_slice. rewrite arr_slice_nat_nth by exact Hk.
    rewrite arr_get_of_list_nth' by lia. rewrite nth_firstn, nth_skipn. replace (k <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hk).
    f_equal. lia.
Qed.

Lemma din_bytes : forall m L inp i n, din m L inp -> 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  bytes_at psegs m (dl_NI L + i) (zb8 (arr_slice (arr_of_list inp) i n)).
Proof.
  intros m L inp i n D Hi Hn Hin. unfold din in D. unfold zlength in Hin.
  rewrite (arr_slice_of_list inp i n Hi Hn ltac:(unfold zlength; lia)).
  rewrite <- (firstn_skipn (Z.to_nat i) (zb8 inp)) in D. apply bytes_at_app in D. destruct D as [_ D].
  rewrite length_firstn, zb8_length in D. replace (Z.of_nat (Nat.min (Z.to_nat i) (length inp))) with i in D by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp))) in D. apply bytes_at_app in D. destruct D as [D _].
  unfold zb8 in *. rewrite skipn_map, firstn_map in D. exact D.
Qed.

Lemma adler32_call : adler32_stmt -> forall (adler B lo : Z) (d : list byte)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
    bytes_at psegs m B d -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 ->
    (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
    evt psegs (adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_spec adler B d) lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ADLER32) fc None m (seg_rom psegs)).
Proof. intros H. intros. eapply H; eassumption. Qed.

Ltac set_x12 v E :=
  lazymatch goal with
  | |- evt ?sg ?Q (MS (TNode ?Lt None (TNode (TNode ?A ?o4 (TNode ?B (Some ?old) ?C)) ?o2 ?D)) ?F ?pc ?fc ?rv ?m ?rom) =>
      replace (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some old) C)) o2 D)) F pc fc rv m rom)
         with (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some v) C)) o2 D)) F pc fc rv m rom) by (rewrite E; reflexivity)
  end.

