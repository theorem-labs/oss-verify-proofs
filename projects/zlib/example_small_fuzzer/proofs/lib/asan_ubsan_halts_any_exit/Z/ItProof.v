(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItMath.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItSort.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItSimPre.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItSim2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItCover.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItShape.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require ItTable.
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItMath.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItSort.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItSimPre.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItSim2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItCover.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItShape.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ItTable.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition may_link_op (op : Z) : bool :=
  (Z.land op 240 =? 0) || ((Z.land op 16 =? 0) && (Z.land op 64 =? 0)).

Lemma may_link_code_op : forall e, may_link e = may_link_op (code_op e).
Proof. reflexivity. Qed.

Lemma forallb_seq : forall f n k, forallb f (seq 0 n) = true -> (k < n)%nat -> f k = true.
Proof.
  intros f n k H Hk. apply (proj1 (forallb_forall f (seq 0 n)) H). apply in_seq. lia.
Qed.

Lemma forallb_nth : forall f (l : list Z) k, forallb f l = true -> (k < length l)%nat -> f (nth k l 0) = true.
Proof.
  intros f l k H Hk. apply (proj1 (forallb_forall f l) H). apply nth_In. exact Hk.
Qed.

Lemma lext_nolink : forall k, (k < 31)%nat -> may_link_op (nth k lext_l 0) = false.
Proof.
  intros k Hk. apply Bool.negb_true_iff.
  apply (forallb_nth (fun v => negb (may_link_op v)) lext_l k); [vm_compute; reflexivity | exact Hk].
Qed.

Lemma dext_nolink : forall k, (k < 32)%nat -> may_link_op (nth k dext_l 0) = false /\ nth k dext_l 0 <> 0.
Proof.
  intros k Hk.
  pose proof (forallb_nth (fun v => negb (may_link_op v) && negb (v =? 0)) dext_l k ltac:(vm_compute; reflexivity) Hk) as H.
  cbn beta in H. apply Bool.andb_true_iff in H as [A B]. apply Bool.negb_true_iff in A. apply Bool.negb_true_iff in B.
  apply Z.eqb_neq in B. split; assumption.
Qed.

Lemma lens_values_ok : forall k, (k < 31)%nat ->
  16 <= nth k lext_l 0 < 32 -> nth k lbase_l 0 + Z.shiftl 1 (Z.land (nth k lext_l 0) 15) - 1 <= 258.
Proof.
  intros k Hk Hop.
  pose proof (forallb_seq (fun k => let op := nth k lext_l 0 in
                                   negb ((16 <=? op) && (op <? 32)) || (nth k lbase_l 0 + Z.shiftl 1 (Z.land op 15) - 1 <=? 258))
                          31 k ltac:(vm_compute; reflexivity) Hk) as H.
  cbn beta zeta in H. apply Bool.orb_true_iff in H as [H|H].
  - apply Bool.negb_true_iff in H. apply Bool.andb_false_iff in H as [H|H]; [apply Z.leb_gt in H | apply Z.ltb_ge in H]; lia.
  - apply Z.leb_le in H. exact H.
Qed.

(* [comment removed for export] *)
Lemma sym_entry_nolink : forall ty s, 0 <= s < nsyms ty ->
  fst (sym_entry ty s) = 0 \/ may_link_op (fst (sym_entry ty s)) = false.
Proof.
  intros ty s Hs. destruct ty; cbn [sym_entry nsyms] in *.
  - left. reflexivity.
  - destruct (Z.ltb_spec s 256); [left; reflexivity|].
    destruct (Z.eqb_spec s 256); [right; reflexivity|].
    right. cbn [fst]. apply lext_nolink. lia.
  - right. cbn [fst]. apply (proj1 (dext_nolink (Z.to_nat s) ltac:(lia))).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Runs.
  Variable ty : codetype.
Variable lens1 : arr.
Variable lens2 : arr.
Variable lens_ofs : Z.
Variable codes : Z.
Variable tbl1 : arr.
Variable tbl2 : arr.
Variable table : Z.
Variable bits : Z.
Variable work1 : arr.
Variable work2 : arr.
  Hypothesis HR : it_inputs_related ty lens1 lens2 lens_ofs codes tbl1 tbl2 table bits work1 work2.
  #[local] Set Default Proof Using "HR".

  Definition LL : list Z := lens_list lens1 lens_ofs codes.
  Definition WL : list Z := wl_of LL.

  Lemma HR' :
    arr_len tbl1 = arr_len tbl2 /\ arr_len work1 = arr_len work2 /\
    0 <= codes <= 288 /\ codes <= arr_len work1 /\
    0 <= table /\ table + it_room ty <= arr_len tbl1 /\
    1 <= bits <= 15 /\
    (forall i, lens_ofs <= i < lens_ofs + codes -> arr_get lens1 i = arr_get lens2 i) /\
    (forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens1 i <= 15) /\
    it_ty_ok ty lens1 lens_ofs codes bits.
  Proof. exact HR. Qed.

  Lemma LL2 : LL = lens_list lens2 lens_ofs codes.
  Proof.
    pose proof HR' as (_ & _ & Hc & _ & _ & _ & _ & Hag & _). unfold LL, lens_list.
    apply map_ext_in. intros n Hn. apply in_seq in Hn. apply Hag. lia.
  Qed.

  Lemma Hlens2 : forall i, lens_ofs <= i < lens_ofs + codes -> 0 <= arr_get lens2 i <= 15.
  Proof. pose proof HR' as (_ & _ & _ & _ & _ & _ & _ & Hag & Hrg & _). intros i Hi. rewrite <- Hag by lia. apply Hrg. lia. Qed.

  Lemma Hty1 : ty = CODES -> codes <= 19.
  Proof. pose proof HR' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & T). intros ->. cbn in T. lia. Qed.

  Lemma LL_Forall : Forall (fun l => 0 <= l <= 15) LL.
  Proof. pose proof HR' as (_ & _ & _ & _ & _ & _ & _ & _ & Hrg & _). unfold LL. apply lens_list_Forall. exact Hrg. Qed.

  Lemma LL_ty_ok : ty_ok ty LL bits.
  Proof.
    pose proof HR' as (_ & _ & Hc & _ & _ & _ & _ & _ & _ & T). unfold ty_ok. unfold it_ty_ok in T.
    assert (E : NC LL = codes) by (unfold LL; apply NC_lens; lia).
    destruct ty; rewrite ?E; try lia.
    destruct T as [A [B C]]. split; [lia|]. split; [lia|].
    unfold LL, lens_list. apply Forall_map. apply Forall_forall. intros n Hn. apply in_seq in Hn. apply C. lia.
  Qed.

  Lemma run1 : inflate_table ty lens1 lens_ofs codes tbl1 table bits work1 =
    (let '(ret, ws, toff, bits', ww) := it_abs WL LL ty table bits in (ret, applyw ws tbl1, toff, bits', applyw ww work1)).
  Proof.
    pose proof HR' as (_ & _ & Hc & Hw & _ & _ & Hb & _ & Hrg & _).
    apply (inflate_table_abs ty lens1 lens_ofs codes LL WL table bits Hc Hrg eq_refl eq_refl Hty1 Hb). exact Hw.
  Qed.

  Lemma run2 : inflate_table ty lens2 lens_ofs codes tbl2 table bits work2 =
    (let '(ret, ws, toff, bits', ww) := it_abs WL LL ty table bits in (ret, applyw ws tbl2, toff, bits', applyw ww work2)).
  Proof.
    pose proof HR' as (_ & Hw12 & Hc & Hw & _ & _ & Hb & _ & Hrg & _).
    apply (inflate_table_abs ty lens2 lens_ofs codes LL WL table bits Hc Hlens2 LL2 eq_refl Hty1 Hb). lia.
  Qed.

  Lemma props : let '(ret, ws, toff, bits', ww) := it_abs WL LL ty table bits in
    ret = 0 ->
    1 <= bits' <= 15 /\ table + 2 ^ bits' <= toff <= table + it_room ty /\
    (forall i v, In (i, v) ws -> table <= i < toff) /\
    (forall i, table <= i < toff -> In i (map fst ws)) /\
    (forall i v, In (i, v) ws -> entry_shape ty bits' (toff - table) (i - table) v).
  Proof.
    pose proof HR' as (_ & _ & _ & _ & _ & _ & Hb & _).
    exact (it_abs_props WL LL table bits LL_Forall eq_refl Hb ty LL_ty_ok).
  Qed.
End Runs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Ltac setup HR :=
  pose proof (run1 _ _ _ _ _ _ _ _ _ _ _ HR) as R1;
  pose proof (run2 _ _ _ _ _ _ _ _ _ _ _ HR) as R2;
  pose proof (props _ _ _ _ _ _ _ _ _ _ _ HR) as PR;
  pose proof (HR' _ _ _ _ _ _ _ _ _ _ _ HR) as (Ht12 & Hw12 & Hc & Hw & Ht0 & Htr & Hb & Hag & Hrg & Hty);
  cbv zeta; rewrite R1; try rewrite R2; clear R1 R2;
  match goal with |- context [it_abs ?a ?b ?c ?d ?e] =>
    destruct (it_abs a b c d e) as [[[[ret ws] toff] bits'] ww] end;
  cbn [fst snd].

Theorem inftrees_shapes_proof : inftrees_shapes.
Proof.
  intros ty lens1 lens2 lens_ofs codes tbl1 tbl2 table bits work1 work2 HR. setup HR.
  intros Hret i Hi. destruct (PR Hret) as (P1 & P2 & P3 & P4 & P5).
  apply (applyw_all (fun i v => entry_shape ty bits' (toff - table) (i - table) v)); [exact P5 | apply P4; exact Hi | lia].
Qed.

Theorem inftrees_coverage_proof : inftrees_coverage.
Proof.
  intros ty lens1 lens2 lens_ofs codes tbl1 tbl2 table bits work1 work2.
  split; [|split; [|split]]; intros HR; setup HR.
  - (* [comment removed for export] *)
    split; [reflexivity|]. intros Hret. destruct (PR Hret) as (P1 & P2 & P3 & P4 & P5).
    rewrite Z.shiftl_1_l. split; [reflexivity|]. split; [reflexivity|]. split; [exact P1|]. split; [exact P2|]. split.
    + intros i Hi. apply applyw_agree; [exact Ht12 | apply P4; exact Hi | lia].
    + intros i Hi. split; apply applyw_notin; intros Hin; apply in_map_iff in Hin as [[j v] [E Hin]]; cbn in E; subst j;
        apply P3 in Hin; lia.
  - (* [comment removed for export] *)
    intros Hret x Hx. destruct (PR Hret) as (P1 & P2 & P3 & P4 & P5). rewrite Z.shiftl_1_l in *. cbv zeta.
    rewrite Z.shiftl_1_l. intros HM HO.
    assert (SH : entry_shape ty bits' (toff - table) (table + x - table) (arr_get (applyw ws tbl1) (table + x))).
    { apply (applyw_all (fun i v => entry_shape ty bits' (toff - table) (i - table) v)); [exact P5 | apply P4; lia | lia]. }
    replace (table + x - table) with x in SH by lia.
    rewrite may_link_code_op in HM.
    destruct SH as [(s & len & Hs & Hlen & Eop & Eval & _) | [(Hxr & Hbits & Hop & Hv1 & Hv2) | (Eop & _)]].
    + exfalso. rewrite Eop in HM, HO. destruct (sym_entry_nolink ty s Hs) as [E|E]; [exact (HO E) | rewrite E in HM; discriminate HM].
    + rewrite ?Z.shiftl_1_l. repeat split; lia.
    + exfalso. rewrite Eop in HM. cbn in HM. discriminate HM.
  - (* [comment removed for export] *)
    intros Hret i Hi. destruct (PR Hret) as (P1 & P2 & P3 & P4 & P5). rewrite Z.shiftl_1_l in *. cbv zeta. intros HM.
    pose proof (Z.pow_nonneg 2 bits' ltac:(lia)).
    assert (SH : entry_shape ty bits' (toff - table) (i - table) (arr_get (applyw ws tbl1) i)).
    { apply (applyw_all (fun i v => entry_shape ty bits' (toff - table) (i - table) v)); [exact P5 | apply P4; lia | lia]. }
    rewrite may_link_code_op in HM.
    destruct SH as [(s & len & Hs & Hlen & Eop & Eval & _) | [(Hxr & _) | (Eop & _)]].
    + rewrite Eop in HM |- *. destruct (sym_entry_nolink ty s Hs) as [E|E]; [exact E | rewrite E in HM; discriminate HM].
    + exfalso. lia.
    + exfalso. rewrite Eop in HM. cbn in HM. discriminate HM.
  - (* [comment removed for export] *)
    intros Hret Hty' i Hi. subst ty. destruct (PR Hret) as (P1 & P2 & P3 & P4 & P5). cbv zeta. intros Hop.
    assert (SH : entry_shape LENS bits' (toff - table) (i - table) (arr_get (applyw ws tbl1) i)).
    { apply (applyw_all (fun i v => entry_shape LENS bits' (toff - table) (i - table) v)); [exact P5 | apply P4; lia | lia]. }
    destruct SH as [(s & len & Hs & Hlen & Eop & Eval & _) | [(Hxr & Hbits & Hop2 & _) | (Eop & _)]].
    + cbn [sym_entry nsyms] in Hs, Eop, Eval.
      destruct (Z.ltb_spec s 256); [cbn in Eop; lia|]. destruct (Z.eqb_spec s 256); [cbn in Eop; lia|].
      cbn [fst snd] in Eop, Eval. rewrite Eop, Eval in *. apply lens_values_ok; [lia | exact Hop].
    + exfalso. lia.
    + exfalso. lia.
Qed.
