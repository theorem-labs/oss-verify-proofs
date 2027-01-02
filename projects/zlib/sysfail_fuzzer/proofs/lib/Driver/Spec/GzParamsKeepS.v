(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzWrite_m GzSetparamsM StrError SysReach.
Open Scope Z_scope.
Open Scope bool_scope.

Lemma params_step_mode : forall g level strategy, gz_mode (GzSetparamsM.params_step g level strategy) = gz_mode g.
Proof.
  intros g level strategy. unfold GzSetparamsM.params_step. destruct (gz_strm g); try reflexivity.
  match goal with |- context [let '(_, _) := ?p in _] => destruct p end.
  unfold GzWrite_m.in_adv. reflexivity.
Qed.

Lemma gzsetparams_m_runkeep_of :
  (forall g, SysReach.gz_runkeep (gz_mode g) snd
     (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)) ->
  (forall g fl, SysReach.gz_runkeep (gz_mode g) snd
     (fun hk => GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g fl)) ->
  forall g level strategy, SysReach.gz_runkeep (gz_mode g) snd
    (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g level strategy).
Proof.
  intros HZ HC g level strategy. unfold GzSetparamsM.gzsetparams_m.
  match goal with |- context [if ?b then ZIface.sret (_, g) else _] => destruct b end;
    [apply SysReach.gz_runkeep_ret; reflexivity|].
  apply (SysReach.gz_runkeep_bind (gz_mode g) (fun g' => g') snd); [apply SysReach.gz_runkeep_gz_error_h| intros g1 M1].
  destruct ((level =? gz_level g1) && (strategy =? gz_strategy g1)); [apply SysReach.gz_runkeep_ret; exact M1|].
  apply (SysReach.gz_runkeep_bind (gz_mode g) snd snd).
  - destruct (gz_skip g1 =? 0); [apply SysReach.gz_runkeep_ret; exact M1| rewrite <- M1; apply HZ].
  - intros [r1 g2] M2. cbn [snd] in M2. cbv beta iota.
    destruct (r1 =? -1); [apply SysReach.gz_runkeep_ret; exact M2|].
    apply (SysReach.gz_runkeep_bind (gz_mode g) snd snd).
    + destruct (gz_size g2 =? 0); [apply SysReach.gz_runkeep_ret; exact M2|].
      destruct (gz_avail_in g2 =? 0); [apply SysReach.gz_runkeep_ret; cbn [snd]; rewrite params_step_mode; exact M2|].
      apply (SysReach.gz_runkeep_bind (gz_mode g) snd snd); [rewrite <- M2; apply HC| intros [r2 g3] M3].
      cbn [snd] in M3. cbv beta iota. apply SysReach.gz_runkeep_ret. cbn [snd].
      destruct (r2 =? -1); [exact M3| rewrite params_step_mode; exact M3].
    + intros [r2 g3] M3. cbn [snd] in M3. cbv beta iota.
      destruct (r2 =? -1); apply SysReach.gz_runkeep_ret; exact M3.
Qed.
