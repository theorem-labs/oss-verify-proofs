(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Inst: the output budget at GzW's instance, in GzMW law shapes

    With [dbud d := E_Pot.ebud (dd_x d)], [DK = 12], [FK = 5] ([E_Core.echarge fl] is
    [if fl13 fl then 5 else 0] by conversion), on a state with [dinvq (dd_x d)]:
    - [gd_E1]: HDEF's E1 clauses for [DInstance.gd_deflate_of] (from [E_E1.deflate_core_E1]);
    - [gd_quiet]: HQUIET (E2) for it (from [E_Q.deflate_core_quiet13]);
    - [gd_params_E]: HPARAMS' two budget clauses for [DP_Bridge.gd_params_of] (from [E_Params.dparams_E]);
    - [gd_reset_E]: HRESET's [dbud (d_reset d) <= HB0] with [HB0 = 23] (from [E_Reset.dreset_E]); DINIT's is
      [E_Init.dinit_E] on [DInit2c.dinitG2_of], the state [DInstance.gd_init2_of] returns. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd Br_dpq DA_ParamsBr E_Pot E_Core E_E1 E_Q E_Reset
  E_Params.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the call record [DInstance.dcall] is well formed *)
Lemma bytes_ok_map256 : forall l, bytes_okP (map (fun v => v mod 256) l).
Proof.
  intros l. unfold bytes_okP. apply Forall_forall. intros b Hb. apply in_map_iff in Hb as (v & <- & _).
  apply Z.mod_pos_bound. lia.
Qed.

Lemma dcall_ok : forall c inb ao, zstrm_okP (zstrm_of_cs c) -> 0 <= ao < 2 ^ 31 -> Z.of_nat (length inb) < 2 ^ 31 ->
  dcall_wf (dcall c inb ao).
Proof.
  intros c inb ao Z A L. unfold dcall_wf. split; [exact Z|]. split; [change (0 <= ao < 2 ^ 32); lia|].
  split; [change (zlength (map (fun v => v mod 256) inb) < 2 ^ 32); unfold zlength; rewrite length_map; lia|].
  exact (bytes_ok_map256 inb).
Qed.

Lemma dcall_len : forall c inb ao, Z.of_nat (length inb) < 2 ^ 31 -> zlength (zc_input (dcall c inb ao)) < 2 ^ 31.
Proof.
  intros c inb ao L. change (zlength (map (fun v => v mod 256) inb) < 2 ^ 31). unfold zlength. rewrite length_map.
  exact L.
Qed.

(** E1 *)
Theorem gd_E1 : forall ptr (d : dstate ptr) inb ao fl,
  dinvq (dd_x d) -> 0 <= fl <= Z_BLOCK -> Z.of_nat (length inb) < 2 ^ 31 -> 0 <= ao < 2 ^ 31 ->
  let '(d', used, outb, rc) := gd_deflate_of d inb ao fl in
  Z.of_nat (length outb) + ebud (dd_x d') <= ebud (dd_x d) + 12 * used + echarge fl /\ 0 <= ebud (dd_x d').
Proof.
  intros ptr d inb ao fl HI HF HL HA.
  pose proof (deflate_core_E1 (dd_x d) (dcall (ds_strm (dd_x d)) inb ao) fl HI
                (dcall_ok _ inb ao (dinvq_zok _ HI) HA HL) HF (dcall_len _ inb ao HL) (proj2 HA)) as [E N].
  unfold gd_deflate_of, call_strm. cbv zeta.
  destruct (deflate_core (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) inb ao))) fl)
    as [x1 rc].
  cbn [fst] in E, N. cbv beta iota. cbn [dd_x set_dx]. rewrite length_rev. lia.
Qed.

(** E2: after a call at flush 1-3 that wrote something and left room, a call with no input writes nothing *)
Theorem gd_quiet : forall ptr (d : dstate ptr) inb ao fl,
  dinvq (dd_x d) -> Z.of_nat (length inb) < 2 ^ 31 -> 0 <= ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := gd_deflate_of d inb ao fl in
  0 < Z.of_nat (length outb) < ao ->
  forall ao', 0 < ao' < 2 ^ 31 -> let '(_, _, outb', _) := gd_deflate_of d1 [] ao' fl in outb' = [].
Proof.
  intros ptr d inb ao fl HI HL HA Hf.
  pose proof (deflate_core_quiet13 (dd_x d) (dcall (ds_strm (dd_x d)) inb ao) fl HI
                (dcall_ok _ inb ao (dinvq_zok _ HI) HA HL) ltac:(unfold Z_BLOCK; lia) (dcall_len _ inb ao HL)
                (proj2 HA) ltac:(unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH; lia)) as Q.
  unfold gd_deflate_of, call_strm. cbv zeta.
  destruct (deflate_core (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) inb ao))) fl)
    as [x1 rc].
  cbn [fst] in Q. cbv beta iota. cbn [dd_x set_dx]. rewrite length_rev.
  intros Hroom ao' Hao'.
  pose proof (Q Hroom (dcall (ds_strm x1) [] ao') eq_refl (proj1 Hao')) as Q2.
  destruct (deflate_core (DeflateState.set_strm x1 (cstrm_of_call (dcall (ds_strm x1) [] ao'))) fl) as [x2 rc2].
  cbn [fst] in Q2. cbv beta iota. rewrite Q2. reflexivity.
Qed.

(** HPARAMS' budget clauses: deflateParams pays no charge *)
Theorem gd_params_E : forall ptr (d : dstate ptr) ao lv st, dinvq (dd_x d) -> 0 <= ao < 2 ^ 31 ->
  let '(d', outb, rc) := gd_params_of d ao lv st in
  Z.of_nat (length outb) + ebud (dd_x d') <= ebud (dd_x d) /\ 0 <= ebud (dd_x d').
Proof.
  intros ptr d ao lv st HI HA.
  pose proof (dparams_E (dd_x d) lv st ao HI HA) as P. cbv zeta in P.
  unfold gd_params_of, call_strm. cbv zeta.
  change (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) [] ao))) with (dp_x0 (dd_x d) ao).
  destruct (deflateParams_core (dp_x0 (dd_x d) ao) lv st) as [x1 rc].
  cbn [fst] in P. cbv beta iota. cbn [dd_x set_dx]. rewrite length_rev. exact P.
Qed.

(** HRESET's budget clause *)
Theorem gd_reset_E : forall ptr (d : dstate ptr), dinvq (dd_x d) -> ebud (dd_x (gd_reset_of d)) = 23.
Proof. intros ptr d HI. unfold gd_reset_of, set_dx. cbn [dd_x]. exact (dreset_E (dd_x d) HI). Qed.
