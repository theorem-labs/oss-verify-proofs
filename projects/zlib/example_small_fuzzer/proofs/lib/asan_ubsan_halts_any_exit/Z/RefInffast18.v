(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInffast2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInffast3.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefInffast17.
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
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastMem.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastMem.ItableMem2.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require InffastCtx.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.InffastCtx.ISLayout.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInffast1.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInffast2.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInffast3.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z.RefInffast17.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma len_if_eq : forall x f e,
  0 <= f_hold f < 2 ^ f_bits f -> 0 <= f_bits f < 64 -> 0 <= e < 16 -> 0 <= f_len f < 65536 ->
  (e <> 0 -> f_bits f < e -> 0 <= arr_get (x_input x) (f_in f) < 256 /\ e <= f_bits f + 8) ->
  (if negb (e =? 0) then
     fdrop (fset_len (if f_bits f <? e then fpull x f else f)
              (wrap32 (f_len (if f_bits f <? e then fpull x f else f)
                       + Z.land (wrap32 (f_hold (if f_bits f <? e then fpull x f else f))) (zmask e)))) e
   else f)
  = (let '(i, h, b, l) := RefInffast3.len_step (x_input x) (f_in f) (f_hold f) (f_bits f) (f_len f) e in
     mkF i (f_out f) h b l (f_dist f) (f_op f) (f_from f) (f_ob f)).
Proof.
  intros x f e Hh Hb He Hl Hv. unfold RefInffast3.len_step.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  destruct (Z.eqb_spec e 0) as [He0|He0]; cbn [negb]; [destruct f; reflexivity|].
  destruct (Z.ltb_spec (f_bits f) e) as [Hlt|Hge].
  - destruct (Hv He0 Hlt) as [Hin Hle].
    destruct (fpull_eq x f ltac:(lia) ltac:(lia) ltac:(lia) Hin) as [E B]. rewrite E.
    cbn [f_len f_hold f_in f_out f_bits f_dist f_op f_from f_ob fset_len]. rewrite fdrop_eq.
    cbn [f_len f_hold f_in f_out f_bits f_dist f_op f_from f_ob fset_len].
    pose proof (Z.pow_pos_nonneg 2 (f_bits f) ltac:(lia) ltac:(lia)) as Hp.
    assert (H0 : 0 <= f_hold f + arr_get (x_input x) (f_in f) * 2 ^ f_bits f) by nia.
    pose proof (Z.mod_pos_bound (f_hold f + arr_get (x_input x) (f_in f) * 2 ^ f_bits f) (2 ^ e) Hpe0) as Hm.
    rewrite land_wrap32_zmask by lia. rewrite (wrap32_id (f_len f + _)) by lia.
    rewrite Z.shiftr_div_pow2 by lia. rewrite (wrap32_id (f_bits f + 8 - e)) by lia.
    f_equal; lia.
  - rewrite fdrop_eq. cbn [f_len f_hold f_in f_out f_bits f_dist f_op f_from f_ob fset_len].
    pose proof (Z.mod_pos_bound (f_hold f) (2 ^ e) Hpe0) as Hm.
    rewrite land_wrap32_zmask by lia. rewrite (wrap32_id (f_len f + _)) by lia.
    rewrite Z.shiftr_div_pow2 by lia. rewrite (wrap32_id (f_bits f - e)) by lia.
    f_equal; lia.
Qed.

(* [comment removed for export] *)
Lemma dodist_ok_bits : forall x st IN ON WN k h f, dodist_ok x st IN ON WN k h f = true -> code_bits h <= f_bits f.
Proof.
  intros x st IN ON WN [|k] h f H; cbn [dodist_ok] in H; [discriminate H|].
  apply andb_prop in H as [H _]. apply Z.leb_le in H. exact H.
Qed.

Section Walk.

(* [comment removed for export] *)
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?mod64_id by lia; rewrite ?mod32_id by lia; lia.

(* [comment removed for export] *)
Local Ltac mlia := Z.to_euclidean_division_equations; lia.

End Walk.

(* [comment removed for export] *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
