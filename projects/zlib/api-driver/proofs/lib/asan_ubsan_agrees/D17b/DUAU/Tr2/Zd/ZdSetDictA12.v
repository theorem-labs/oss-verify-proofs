From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4.
Import ListNotations.
Open Scope Z_scope.

Lemma sdm_badA : forall X z (d : list Z), deflateStateCheck X = false ->
  (ds_wrap X = 2 \/ (ds_wrap X = 1 /\ ds_status X <> 42) \/ ds_lookahead X <> 0) ->
  Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d =
    (set_strm X (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros X z d CHK BADC. rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  change (deflateStateCheck (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (deflateStateCheck X). rewrite CHK.
  change (ds_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_wrap X).
  change (ds_status (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_status X).
  change (ds_lookahead (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_lookahead X).
  replace ((ds_wrap X =? 2) || ((ds_wrap X =? 1) && negb (ds_status X =? INIT_STATE)) || negb (ds_lookahead X =? 0))
    with true; [reflexivity|].
  symmetry. destruct BADC as [E|[(E1 & E2)|E]].
  - rewrite E. reflexivity.
  - rewrite E1. rewrite (proj2 (Z.eqb_neq (ds_status X) INIT_STATE) ltac:(unfold INIT_STATE; exact E2)). reflexivity.
  - rewrite (proj2 (Z.eqb_neq (ds_lookahead X) 0) E). cbn [negb]. rewrite Bool.orb_true_r. reflexivity.
Qed.

Lemma sdm_ok1A : forall X z (d : list Z), deflateStateCheck X = false -> ds_wrap X = 1 -> ds_status X = 42 ->
  ds_lookahead X = 0 ->
  Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d =
    (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d,
     zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X (zs_set_adler (adler32_upd (zs_adler z) d) z) 1 d)) Z_OK).
Proof.
  intros X z d CHK W1 ST L0. rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  change (deflateStateCheck (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (deflateStateCheck X). rewrite CHK.
  change (ds_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_wrap X).
  change (ds_status (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_status X).
  change (ds_lookahead (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_lookahead X).
  replace ((ds_wrap X =? 2) || ((ds_wrap X =? 1) && negb (ds_status X =? INIT_STATE)) || negb (ds_lookahead X =? 0))
    with false.
  2: { symmetry. rewrite W1, ST, L0. reflexivity. }
  rewrite ZdDeqDictU4.sd_mainp_eq.
  assert (EP : ZdDeqDictU4.sd_pre (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (ds_wrap X) d
               = set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 (zs_set_adler (adler32_upd (zs_adler z) d) z)))) 0).
  { unfold ZdDeqDictU4.sd_pre. rewrite W1. reflexivity. }
  rewrite EP. rewrite W1. unfold ZdSetDictA4.sd_FxA, ZdSetDictA4.sd_cutX. cbv zeta. reflexivity.
Qed.

Lemma sdm_ok0A : forall X z (d : list Z), deflateStateCheck X = false -> ds_wrap X <> 1 -> ds_wrap X <> 2 ->
  ds_lookahead X = 0 ->
  Deflate.deflateSetDictionary_m X (mkZCall [] 0 z) d =
    (ZdSetDictA4.sd_FxA X z (ds_wrap X) d, zret_of_cs (ds_strm (ZdSetDictA4.sd_FxA X z (ds_wrap X) d)) Z_OK).
Proof.
  intros X z d CHK W1 W2 L0. rewrite ZdDeqDictU4.sdm_eq. cbv zeta.
  change (deflateStateCheck (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (deflateStateCheck X). rewrite CHK.
  change (ds_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_wrap X).
  change (ds_status (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_status X).
  change (ds_lookahead (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) with (ds_lookahead X).
  replace ((ds_wrap X =? 2) || ((ds_wrap X =? 1) && negb (ds_status X =? INIT_STATE)) || negb (ds_lookahead X =? 0))
    with false.
  2: { symmetry. rewrite L0, (proj2 (Z.eqb_neq _ _) W2), (proj2 (Z.eqb_neq _ _) W1). reflexivity. }
  rewrite ZdDeqDictU4.sd_mainp_eq.
  assert (EP : ZdDeqDictU4.sd_pre (set_strm X (cstrm_of_call (mkZCall [] 0 z))) (ds_wrap X) d
               = set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z))) 0).
  { unfold ZdDeqDictU4.sd_pre. rewrite (proj2 (Z.eqb_neq _ _) W1). reflexivity. }
  rewrite EP. unfold ZdSetDictA4.sd_FxA, ZdSetDictA4.sd_cutX. cbv zeta. reflexivity.
Qed.
