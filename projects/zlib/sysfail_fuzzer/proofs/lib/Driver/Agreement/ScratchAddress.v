(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPutsAddr47S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzPut_m GzErrorS ZHooksS StrError GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSA.
Open Scope Z_scope.

 
Section Addresses.
  Context {G : Type} (hk : ZHooksS.gzhooks G).
  Variables sc1 sc2 : Z.

  Local Ltac write_addresses :=
    apply gz_write_m47; intros g1 g2 e m H; apply gz_error_h47; exact H.

  Lemma gzwrite_sc g bs len :
    srel47 eq (GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g sc1 bs len)
              (GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g sc2 bs len).
  Proof.
    unfold GzWrite_m.gzwrite_m.
    destruct (negb (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) ||
      (negb (GzStateS.gz_err g =? GzStateS.Z_OK) && (GzStateS.gz_again g =? 0)))%bool;
      [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros h x <-.
    destruct (2147483648 <=? len); [apply srel47_refl|write_addresses].
  Qed.

  Lemma gzfwrite_sc g bs size nitems :
    srel47 eq (GzPut_m.gzfwrite_m hk g sc1 bs size nitems)
              (GzPut_m.gzfwrite_m hk g sc2 bs size nitems).
  Proof.
    unfold GzPut_m.gzfwrite_m.
    destruct (negb (GzPut_m.gz_guard_w g)); [apply srel47_refl|].
    apply (srel47_bind eq); [apply srel47_refl|]. intros h x <-.
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems))%bool;
      [apply srel47_refl|].
    destruct (size * nitems =? 0); [apply srel47_refl|].
    apply (srel47_bind eq); [write_addresses|intros p q <-; apply srel47_refl].
  Qed.
End Addresses.

 
Lemma zliftS_srel {St ptr A} dm df garbage m1 m2 :
  (forall hk, @srel47 ZHooksS.zgS A A eq (m1 hk) (m2 hk)) ->
  @ZHooksS.zliftS St ptr dm df A garbage m1 = @ZHooksS.zliftS St ptr dm df A garbage m2.
Proof.
  intro H. apply functional_extensionality. intro d.
  apply functional_extensionality. intro s. unfold ZHooksS.zliftS.
  unfold DslMonad.bindD, DslMonad.getD. rewrite !Monad.mbind_mret. cbn [fst snd].
  specialize (H (ZHooksS.hooksS garbage) (ZHooksS.gs0 d)).
  destruct H as [[a g] [b h] [E F]| | | ]; try reflexivity.
  cbn in E, F. subst b h. reflexivity.
Qed.

Section Arms.
  Context {St ptr : Type}.
  Variable dm : Z -> Monad.M St (option ptr).
  Variable df : ptr -> Monad.M St unit.
  Variable get_so : St -> Stdio.stdout_st.
  Variable set_so : Stdio.stdout_st -> St -> St.
  Variable stage : N -> Z -> DslMonad.MD St ptr DslZlibS.zt DslZlibS.zobj (list Z).
  Variables sc1 sc2 : Z.

  Lemma write_arm_sc :
    @GzWriteArmS.op_gz_write St ptr dm df get_so set_so stage sc1 =
    @GzWriteArmS.op_gz_write St ptr dm df get_so set_so stage sc2.
  Proof.
    unfold GzWriteArmS.op_gz_write.
    do 3 (apply f_equal; apply functional_extensionality; intro).
    cbv zeta.
    match goal with |- context [GzWriteArmS.gzw_of ?w] =>
      destruct (GzWriteArmS.gzw_of w) as [[[slot hn] g]|]; [|reflexivity] end.
    f_equal. apply zliftS_srel. intro hk. apply gzwrite_sc.
  Qed.

  Lemma fwrite_arm_sc :
    @GzPutArmsS.op_gz_fwrite St ptr dm df get_so set_so stage sc1 =
    @GzPutArmsS.op_gz_fwrite St ptr dm df get_so set_so stage sc2.
  Proof.
    unfold GzPutArmsS.op_gz_fwrite.
    do 4 (apply f_equal; apply functional_extensionality; intro).
    cbv zeta.
    match goal with |- context [GzPutArmsS.gz_of ?w] =>
      destruct (GzPutArmsS.gz_of w) as [[[slot hn] g]|]; [|reflexivity] end.
    f_equal. apply zliftS_srel. intro hk. apply gzfwrite_sc.
  Qed.
End Arms.

Lemma plain_steps_sc sc1 sc2 : ZArmsModelS.ZSTEPS sc1 = ZArmsModelS.ZSTEPS sc2.
Proof.
  apply functional_extensionality. intro op.
  unfold ZArmsModelS.ZSTEPS, ZArmsGenS48.z_stepS_fin, ZArmsGenS.z_stepS_allP.
  rewrite (write_arm_sc _ _ _ _ _ sc1 sc2), (fwrite_arm_sc _ _ _ _ _ sc1 sc2).
  reflexivity.
Qed.

Lemma asan_steps_sc {rc : RunConst.runConstT} resv sc1 sc2 :
  @ZArmsModelSA.ZSTEPSA rc resv sc1 = @ZArmsModelSA.ZSTEPSA rc resv sc2.
Proof.
  apply functional_extensionality. intro op.
  unfold ZArmsModelSA.ZSTEPSA, ZArmsModelSA.z_stepSA_all.
  rewrite (write_arm_sc _ _ _ _ _ sc1 sc2), (fwrite_arm_sc _ _ _ _ _ sc1 sc2).
  reflexivity.
Qed.
