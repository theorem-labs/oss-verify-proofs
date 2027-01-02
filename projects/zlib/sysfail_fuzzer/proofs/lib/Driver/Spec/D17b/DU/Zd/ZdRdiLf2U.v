(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 DeflateParams Api14 DeflPend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiRkBaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiDeflLfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdRdiBlkDefU.
Import ListNotations.

Local Open Scope Z_scope.

Definition lf4 (s : deflate_state) : Z * Z * Z * Z :=
  (ds_last_flush s, ds_strstart s, ds_block_start s, ds_lookahead s).

Lemma lf2_of_lf4 : forall s t, lf4 t = lf4 s -> r_lf2 s -> r_lf2 t.
Proof.
  intros s t E LF. unfold lf4 in E. injection E as E1 E2 E3 E4.
  unfold r_lf2 in *. rewrite E1, E2, E3, E4. exact LF.
Qed.

Lemma lf2_bnd : forall s, ds_strstart s = ds_block_start s -> ds_lookahead s = 0 -> r_lf2 s.
Proof. intros s A B _. exact (conj A B). Qed.

Lemma lf2_set_strm : forall s c, r_lf2 s -> r_lf2 (set_strm s c).
Proof. intros s c. apply lf2_of_lf4. reflexivity. Qed.

Lemma lf2_lm_init14 : forall s, r_lf2 (Api14.lm_init14 s).
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (configuration_table (ds_level s)) as [[[g l] n] c].
  apply lf2_bnd; reflexivity.
Qed.

Lemma lf2_reset14_ok : forall s, deflateStateCheck s = false -> r_lf2 (fst (Api14.deflateReset14 s)).
Proof.
  intros s CK. unfold Api14.deflateReset14. rewrite (ZdRows14U.resetkeep14_eq s CK).
  exact (lf2_lm_init14 _).
Qed.

Lemma lf2_reset14_core : forall s, r_lf2 s -> r_lf2 (fst (Api14.deflateReset14 s)).
Proof.
  intros s LF. destruct (deflateStateCheck s) eqn:CK; [| exact (lf2_reset14_ok s CK)].
  unfold Api14.deflateReset14, Api14.deflateResetKeep14. rewrite CK. exact LF.
Qed.

Theorem lf2_reset14 : forall ds zc, r_lf2 ds -> r_lf2 (fst (Api14.deflateReset14_m ds zc)).
Proof.
  intros ds zc LF. unfold Api14.deflateReset14_m.
  pose proof (lf2_reset14_core (set_strm ds (cstrm_of_call zc)) (lf2_set_strm ds _ LF)) as H.
  destruct (Api14.deflateReset14 (set_strm ds (cstrm_of_call zc))) as [s rc]. exact H.
Qed.

Lemma lf2_core_g : forall gzh s f, 0 <= f -> r_lf2 s -> r_lf2 (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f F0 LF X. pose proof (ZdRdiDeflLfU.lf_deflate_core_g gzh s f F0 X) as E.
  unfold ZdRdiDeflLfU.lff in E. injection E as Ess Ebs Ela _ _ _ Elf _.
  rewrite Ess, Ebs, Ela. apply LF. rewrite <- Elf. exact X.
Qed.

Theorem lf2_deflate_gm : forall gzh ds zc f, 0 <= f -> r_lf2 ds -> r_lf2 (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f F0 LF X. pose proof (ZdRdiDeflLfU.lf_deflate_gm gzh ds zc f F0 X) as E.
  unfold ZdRdiDeflLfU.lff in E. injection E as Ess Ebs Ela _ _ _ Elf _.
  rewrite Ess, Ebs, Ela. apply LF. rewrite <- Elf. exact X.
Qed.

Lemma lf4_switch : forall s level strategy, lf4 (DeflateParams.deflateParams_switch s level strategy) = lf4 s.
Proof.
  intros s level strategy. unfold DeflateParams.deflateParams_switch. cbv zeta.
  destruct (negb (ds_level s =? level)); [| reflexivity].
  destruct (configuration_table level) as [[[g l] n] c].
  destruct ((ds_level s =? 0) && negb (ds_matches s =? 0)); [| reflexivity].
  destruct (ds_matches s =? 1); reflexivity.
Qed.

Theorem lf2_params_switch : forall ds level strategy,
  r_lf2 ds -> r_lf2 (DeflateParams.deflateParams_switch ds level strategy).
Proof. intros ds level strategy. apply lf2_of_lf4. apply lf4_switch. Qed.

Lemma lf2_params_pcore : forall gzh s level strategy,
  r_lf2 s -> r_lf2 (fst (deflateParams_pcore gzh s level strategy)).
Proof.
  intros gzh s level strategy LF. unfold deflateParams_pcore.
  destruct (deflateStateCheck s); [exact LF|]. cbv zeta.
  generalize (if level =? Z_DEFAULT_COMPRESSION then 6 else level). intros lv.
  destruct ((lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy)); [exact LF|].
  match goal with |- context [if ?c then _ else (s, None)] => destruct c end.
  - assert (B : 0 <= Z_BLOCK) by (unfold Z_BLOCK; lia).
    pose proof (lf2_core_g gzh s Z_BLOCK B LF) as H1.
    destruct (deflate_core_g gzh s Z_BLOCK) as [s1 err]. cbn [fst] in H1.
    destruct (err =? Z_STREAM_ERROR); [exact H1|].
    match goal with |- context [if ?c then (s1, Some Z_BUF_ERROR) else _] => destruct c end; [exact H1|].
    exact (lf2_params_switch s1 lv strategy H1).
  - exact (lf2_params_switch s lv strategy LF).
Qed.
