(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim ZApi ZApiD ZHarnessD ZOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate DeflateSafe ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateRel RefInflateSafeD RefInflateSafeS2 RefInflateEqS RefInflateEqB InflateCall.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import HarnessSmall ZApiInst ZTaintI InflateStall InflateStallC InflateStallCS ZInflDict ZInflCheck HarnessDict ZApiInstD ZTaintD ZApiOkD ZDeflCallD ZSetDictOkD InflateCallsD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section SpecLevel.
  Import Prelim ZApiD ZHarnessD ZOkD.

  Lemma JD_exits : forall k x dict dictId okw oks, JD k x ->
    (forall x', idl_step zinstD dict dictId okw oks x = inr (IDdone x') -> iend_rc (iz_s (ids_is x')) = Z_OK)
    /\ (forall rc x', idl_step zinstD dict dictId okw oks x = inr (IDerr rc x') -> - 2 ^ 31 <= rc < 2 ^ 31).
  Proof.
    intros k x dict dictId okw oks [(HJ & Hby & Hlen & Hao) _].
    change (@Prelim.zlength) with (@ZIface.zlength) in *.
    pose proof (JX_facts (ids_is x) HJ) as (HI & _ & _ & _).
    assert (HZC : ZC (mkZCall (ids_inp x) (ids_ao x) (iz_z (ids_is x)))).
    { unfold ZC. cbn [zc_avail_out zc_input]. split; [exact Hao|]. split; [exact Hlen | exact Hby]. }
    pose proof (zid_inflate_facts (ids_inp x) (ids_is x) (ids_ao x) okw HI HZC) as F.
    unfold idl_step. cbn [id_inflate id_adler id_setdict zinstD].
    destruct (zid_inflate (ids_inp x) (ids_is x) (ids_ao x) okw) as [[[is' consumed] bs] rc].
    destruct F as (_ & _ & Frc & FI).
    destruct (negb (i_out_okD _ x bs)).
    { split; [intros x' X; discriminate X | intros rc0 x' X; discriminate X]. }
    destruct (rc =? ZApi.Z_STREAM_END).
    { split; [intros x' X; injection X as <-; cbn [ids_is]; exact (iend_rc_INV _ FI) | intros rc0 x' X; discriminate X]. }
    destruct ((rc =? ZApiD.Z_NEED_DICT) || (rc =? ZApi.Z_OK)).
    2:{ split; [intros x' X; discriminate X | intros rc0 x' X; injection X as <- _; exact Frc]. }
    destruct (negb (i_in_okD _ x consumed)).
    { split; [intros x' X; discriminate X | intros rc0 x' X; discriminate X]. }
    destruct (rc =? ZApi.Z_OK).
    { split; [intros x' X; discriminate X | intros rc0 x' X; discriminate X]. }
    destruct (negb (zs_adler (iz_z is') =? dictId)).
    { split; [intros x' X; discriminate X | intros rc0 x' X; discriminate X]. }
    pose proof (isetdict_p_rc_range (wans oks) (iz_s is') (iz_z is') dict) as R2.
    unfold zi_setdict. destruct (isetdict_p (wans oks) (iz_s is') (iz_z is') dict) as [[s2 zr2] b2]. cbn [fst snd] in R2.
    destruct (zr_rc zr2 =? ZApi.Z_OK).
    { split; [intros x' X; discriminate X | intros rc0 x' X; discriminate X]. }
    split; [intros x' X; discriminate X | intros rc0 x' X; injection X as <- _; exact R2].
  Qed.

  Lemma dend_rc_int : forall s, - 2 ^ 31 <= dend_rc s < 2 ^ 31.
  Proof.
    intros s. unfold dend_rc. destruct (deflateStateCheck s); [| destruct (ds_status s =? BUSY_STATE)];
      unfold ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR, ZIface.Z_OK; lia.
  Qed.

  Lemma dd_init_eq : forall p, dd_init zinstD p = zdd_init p.
  Proof. intros p. exact (eq_refl (zdd_init p)). Qed.
  Lemma dd_setdict_eq : forall x d, dd_setdict zinstD x d = zdd_setdict x d.
  Proof. intros x d. exact (eq_refl (zdd_setdict x d)). Qed.
  Lemma dd_deflate_eq : forall inp x aout flush, dd_deflate zinstD inp x aout flush = zdd_deflate inp x aout flush.
  Proof. intros inp x aout flush. exact (eq_refl (zdd_deflate inp x aout flush)). Qed.
  Lemma zdd1_eq : forall p dict, @fst (DSD zinstD) Z (zdd_setdict (zdd_init p) dict) = zdd1 p dict.
  Proof. intros p dict. exact (eq_refl (@fst (DSD zinstD) Z (zdd_setdict (zdd_init p) dict))). Qed.

  Theorem zinstD_ok : zapiD_ok zinstD.
  Proof.
    refine (mkZapiDOk zinstD _ _ _ _ JD _ _).
    5:{ intros comprc n Hb Hl Hn. apply JD_init; [exact Hb | exact Hl | exact Hn]. }
    -   intros p dict Hp. exact (zdd_setdict_rc p dict Hp).
    -   intros x n Hn. exact (zdd_bound_range x n Hn).
    -
      intros p dict inp aout flush Hp Hb Hl Hib Hil Hao Hfl.
      unfold bytesD in Hb, Hib. change (@Prelim.zlength) with (@ZIface.zlength) in Hl, Hil.
      pose proof (zdd1_facts p dict Hp Hb ltac:(lia)) as (_ & HDD & _ & _ & _ & Hws & _).
      destruct (zstrm_ok_init p Hp) as (ZOK0 & _ & _).
      pose proof (zdd_init_fields p Hp) as F. cbv zeta in F. destruct F as (Fws & _ & _ & _ & _ & Fwr & _ & _).
      pose proof (dsizes_range p Hp) as (Rw & _).
      pose proof (zdd_setdict_zok (zdd_init p) dict ZOK0 Hb Fwr ltac:(rewrite Fws; lia) : zstrm_okP (dz_z (zdd1 p dict))) as ZOK1.
      pose proof (zdd_deflate_facts inp (zdd1 p dict) aout flush HDD ZOK1 Hib Hil Hao Hfl) as X.
      cbv zeta. rewrite dd_init_eq, dd_setdict_eq, dd_deflate_eq, zdd1_eq.
      revert X. generalize (zdd_deflate inp (zdd1 p dict) aout flush). intros [[[x' consumed] bs] rc] (X1 & X2 & _).
      lazymatch goal with |- _ /\ _ => idtac | |- ?G => fail 100 "zdd_deflate occurrence not abstracted:" G end.
      split; [exact X1 | exact X2].
    -   intros x. cbn [dd_end zinstD]. apply dend_rc_int.
    -
      intros k x dict dictId okw oks HJ.
      destruct (JD_step k x dict dictId okw oks HJ) as [NS GO]. destruct (JD_exits k x dict dictId okw oks HJ) as [EX1 EX2].
      destruct (idl_step zinstD dict dictId okw oks x) as [x'|[x'|x'|rc x'|]] eqn:E.
      + exact (GO x' eq_refl).
      + cbn [id_end zinstD]. exact (EX1 x' eq_refl).
      + exact I.
      + exact (EX2 rc x' eq_refl).
      + exact (NS eq_refl).
  Qed.
End SpecLevel.
