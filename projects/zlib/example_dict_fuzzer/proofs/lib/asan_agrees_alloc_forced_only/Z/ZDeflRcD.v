(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst HarnessDict ZApiInstD ZTaintD ZApiOkD ZDeflCallD ZSetDictOkD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition drc4 (rc : Z) : Prop := rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR.

Lemma drc4_int : forall rc, drc4 rc -> - 2 ^ 31 <= rc < 2 ^ 31.
Proof. intros rc [E|[E|[E|E]]]; rewrite E; unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR; lia. Qed.

Definition orc_ok (r : option Z) : Prop := match r with None => True | Some rc => drc4 rc end.

Lemma zlib_header_rc : forall s, orc_ok (snd (deflate_zlib_header s)).
Proof.
  intros s. unfold deflate_zlib_header. cbv zeta.
  match goal with |- context [if ?b then (_, Some Z_OK) else _] => destruct b end; cbn [snd orc_ok]; [left; reflexivity | exact I].
Qed.

Lemma gzip_header_rc : forall s, orc_ok (snd (deflate_gzip_header s)).
Proof.
  intros s. unfold deflate_gzip_header. cbv zeta.
  match goal with |- context [if ?b then (_, Some Z_OK) else _] => destruct b end; cbn [snd orc_ok]; [left; reflexivity | exact I].
Qed.

Lemma deflate_blocks_rc : forall s flush, orc_ok (snd (deflate_blocks s flush)).
Proof.
  intros s flush. unfold deflate_blocks.
  match goal with |- context [if ?b then _ else (s, None)] => destruct b end; [| exact I].
  destruct (run_compress_func s flush) as [s1 bstate]. cbv zeta.
  destruct (block_state_eqb bstate need_more || block_state_eqb bstate finish_started); [cbn [snd orc_ok]; left; reflexivity|].
  destruct (block_state_eqb bstate block_done); [| exact I].
  match goal with |- context [if ?b then (_, Some Z_OK) else _] => destruct b end; cbn [snd orc_ok]; [left; reflexivity | exact I].
Qed.

Lemma deflate_trailer_rc : forall s, drc4 (snd (deflate_trailer s)).
Proof.
  intros s. unfold deflate_trailer. cbv zeta. cbn [snd].
  match goal with |- drc4 (if ?b then Z_OK else Z_STREAM_END) => destruct b end; [left | right; left]; reflexivity.
Qed.

Lemma err_return_rc : forall s rc, snd (err_return s rc) = rc.
Proof. intros s rc. reflexivity. Qed.

Theorem deflate_core_rc_cases : forall s flush, drc4 (snd (deflate_core s flush)).
Proof.
  intros s flush. unfold deflate_core.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [cbn [snd]; right; right; right; reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [rewrite err_return_rc; right; right; right; reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [rewrite err_return_rc; right; right; left; reflexivity|].
  cbv zeta.
  match goal with |- drc4 (snd (let '(s0, r) := ?hd in _)) => destruct hd as [s1 r1] eqn:E1 end.
  assert (R1 : match r1 with None => True | Some rc => drc4 rc end).
  { destruct (negb (ds_pending (set_last_flush s flush) =? 0)).
    - match type of E1 with (if ?b then _ else _) = _ => destruct b end; inversion E1; subst; [left; reflexivity | exact I].
    - match type of E1 with (if ?b then _ else _) = _ => destruct b end.
      + destruct (err_return (set_last_flush s flush) Z_BUF_ERROR) as [s2 rc2] eqn:E2. inversion E1; subst.
        pose proof (err_return_rc (set_last_flush s flush) Z_BUF_ERROR) as R. rewrite E2 in R. cbn [snd] in R. subst rc2. right; right; left; reflexivity.
      + inversion E1; subst. exact I. }
  destruct r1 as [rc1|]; [cbn [snd]; exact R1|].
  destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)); [rewrite err_return_rc; right; right; left; reflexivity|].
  set (s2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1). clearbody s2.
  match goal with |- drc4 (snd (let '(s0, r) := ?hd in _)) => destruct hd as [s3 r3] eqn:E3 end.
  assert (R3 : orc_ok r3).
  { destruct (ds_status s2 =? INIT_STATE); [| inversion E3; subst; exact I].
    pose proof (zlib_header_rc s2) as X. rewrite E3 in X. exact X. }
  destruct r3 as [rc3|]; [cbn [snd]; exact R3|].
  match goal with |- drc4 (snd (let '(s0, r) := ?hd in _)) => destruct hd as [s4 r4] eqn:E4 end.
  assert (R4 : orc_ok r4).
  { destruct (ds_status s3 =? GZIP_STATE); [| inversion E4; subst; exact I].
    pose proof (gzip_header_rc s3) as X. rewrite E4 in X. exact X. }
  destruct r4 as [rc4|]; [cbn [snd]; exact R4|].
  pose proof (deflate_blocks_rc s4 flush) as R5. destruct (deflate_blocks s4 flush) as [s5 r5]. cbn [snd] in R5.
  destruct r5 as [rc5|]; [cbn [snd]; exact R5|].
  destruct (negb (flush =? Z_FINISH)); [cbn [snd]; left; reflexivity|].
  destruct (ds_wrap s5 <=? 0); [cbn [snd]; right; left; reflexivity|].
  apply deflate_trailer_rc.
Qed.

Theorem deflate_m_rc_cases : forall s zc flush, drc4 (zr_rc (snd (deflate_m s zc flush))).
Proof.
  intros s zc flush. unfold deflate_m.
  pose proof (deflate_core_rc_cases (set_strm s (cstrm_of_call zc)) flush) as R.
  destruct (deflate_core (set_strm s (cstrm_of_call zc)) flush) as [s' rc]. cbn [snd] in R |- *. exact R.
Qed.

Theorem zdd_deflate_rc : forall inp x aout flush,
  let '(_, _, _, rc) := zdd_deflate inp x aout flush in drc4 rc /\ - 2 ^ 31 <= rc < 2 ^ 31.
Proof.
  intros inp x aout flush. unfold zdd_deflate.
  pose proof (deflate_m_rc_cases (dz_s x) (mkZCall inp aout (dz_z x)) flush) as R.
  destruct (deflate_m (dz_s x) (mkZCall inp aout (dz_z x)) flush) as [s' zr]. cbn [snd] in R.
  split; [exact R | exact (drc4_int _ R)].
Qed.

Theorem zdd1_totals : forall p dict, 0 <= p < 256 -> bytes_okP dict -> zlength dict < 256 ->
  0 <= zs_total_in (dz_z (zdd1 p dict)) <= zlength dict /\ zs_total_out (dz_z (zdd1 p dict)) = 0.
Proof.
  intros p dict Hp Hb Hl. pose proof (zlength_nonneg dict) as LN.
  destruct (zstrm_ok_init p Hp) as (ZOK & T0 & O0).
  pose proof (zdd_init_fields p Hp) as F. cbv zeta in F. destruct F as (Fws & _ & _ & _ & _ & Fwr & _ & _).
  pose proof (dsizes_range p Hp) as (Rw & _).
  pose proof (zdd_setdict_totals (zdd_init p) dict ZOK Hb Fwr ltac:(rewrite Fws; lia) ltac:(rewrite T0; lia)) as [X1 X2].
  unfold zdd1. rewrite T0 in X2. rewrite O0 in X1. split; [exact X2 | exact X1].
Qed.
