(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (dstate aptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).




Lemma nZA_same : forall l, MokLogicSA.nZA l = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA l.
Proof. intros l. induction l as [|[b r|t|b] l IH]; cbn; congruence. Qed.

Lemma nZA_app : forall l1 l2, MokLogicSA.nZA (l1 ++ l2) = (MokLogicSA.nZA l1 + MokLogicSA.nZA l2)%nat.
Proof. intros l1 l2. induction l1 as [|[b r|t|b] l1 IH]; cbn; congruence. Qed.

Lemma nZA_frees_of : forall es, MokLogicSA.nZA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es) = 0%nat.
Proof.
  intros es. induction es as [|[b r|t|b] es IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of]; [reflexivity| |exact IH| exact IH].
  rewrite nZA_app, IH. reflexivity.
Qed.

Lemma log_apply_lifo : forall es tail ps (bs : list (N * (aptr * Z))), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.allocs_only es ->
  (MokLogicSA.nZA es <= length ps)%nat ->
  MokLogicSA.log_apply (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es ++ tail) ps bs
  = MokLogicSA.log_apply tail (skipn (MokLogicSA.nZA es) ps) bs.
Proof.
  induction es as [|e es IH]; intros tail ps bs HA Hn; cbn in *; [reflexivity|].
  apply Forall_cons_iff in HA as [He HA]. destruct e as [b r| tk'| b]; [| | destruct He].
  - destruct ps as [|p ps]; cbn in Hn; [lia|]. cbn. rewrite <- app_assoc. rewrite (IH ([ZHooksD.ZF b] ++ tail) ps) by (auto; lia).
    cbn. rewrite N.eqb_refl. reflexivity.
  - apply IH; [exact HA| exact Hn].
Qed.

Lemma log_apply_lifo_id : forall es ps (bs : list (N * (aptr * Z))), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.allocs_only es ->
  length ps = MokLogicSA.nZA (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es) ->
  MokLogicSA.log_apply (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es) ps bs = bs.
Proof.
  intros es ps bs HA Hl. rewrite nZA_app, nZA_frees_of, Nat.add_0_r in Hl.
  rewrite <- (app_nil_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es)), (log_apply_lifo es [] ps bs HA ltac:(lia)).
  destruct (skipn (MokLogicSA.nZA es) ps); reflexivity.
Qed.

Lemma sd_blocks_self : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros d. destruct d; reflexivity. Qed.




Section Lib.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (MokCapsSA.LOGOK REQOK).


  Hypothesis HREQ : MokCapsSA.REQ_ROOM REQOK.

  Lemma req_bounds_lifo : forall es, Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.req_okT es ->
    Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX | _ => True end)
           (es ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of es).
  Proof.
    intros es Hr. apply Forall_app. split.
    - eapply Forall_impl; [| exact Hr]. intros [b r|t|b]; cbn; tauto.
    - clear Hr. induction es as [|[b r|t|b] es IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.frees_of]; [constructor| |exact IH| exact IH].
      apply Forall_app. split; [exact IH| repeat constructor].
  Qed.

  Theorem LIBF2_CAPS : MokPrimSA.LIBF2 LOGOK MokCapsSA.CAPS.
  Proof.
    intros Xdrv d es g k Hc H0 Hroom HA Hr Hn Hlog Htk Hk. rewrite Hlog. split.
    - apply (MokCapsSA.ROOM_ok REQOK HREQ Xdrv [] d); [exact Hc| apply req_bounds_lifo; exact Hr|].
      pose proof (MokCapsSA.capsp_blocks_len _ _ _ Hc) as Hbl. cbn [length] in Hbl.
      rewrite nZA_app, nZA_frees_of, nZA_same.
      unfold MokCapsSA.LIBROOM; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.LIBB_SA_val; lia.
    - intros ps Hlen. unfold MokPrimSA.rplay. rewrite (log_apply_lifo_id es ps _ HA Hlen), sd_blocks_self.
      apply (MokCapsSA.CAPS_VM_ok Xdrv [] d _ Hc); try reflexivity.

      cbn [d_alloc_n sd_alloc_n]. rewrite Htk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia.
      match goal with |- ?a <= ?b + _ => assert (Eab : a = b) by reflexivity; try rewrite Eab; lia end.
  Qed.
End Lib.
