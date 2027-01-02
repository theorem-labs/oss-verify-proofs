                                                                                                                       
                                                                                                                    
                                                              
                                                                                                                        
                                                                      
                                                                                                                     
                                                                                                              
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokPrimA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptr := AsanCtrl.aptr.
Local Notation DS := (dstate aptr zt zobj).

                                                                                                                       
                                             
                                                                                                                       
Lemma nZA_same : forall l, D17b.ASU.MokA.MokLogicA.nZA l = ZLiftFacts.nZA l.
Proof. intros l. induction l as [|[b r|t|b] l IH]; cbn; congruence. Qed.

Lemma nZA_app : forall l1 l2, D17b.ASU.MokA.MokLogicA.nZA (l1 ++ l2) = (D17b.ASU.MokA.MokLogicA.nZA l1 + D17b.ASU.MokA.MokLogicA.nZA l2)%nat.
Proof. intros l1 l2. induction l1 as [|[b r|t|b] l1 IH]; cbn; congruence. Qed.

Lemma nZA_frees_of : forall es, D17b.ASU.MokA.MokLogicA.nZA (ZLogCompress.frees_of es) = 0%nat.
Proof.
  intros es. induction es as [|[b r|t|b] es IH]; cbn [ZLogCompress.frees_of]; [reflexivity| |exact IH| exact IH].
  rewrite nZA_app, IH. reflexivity.
Qed.

Lemma log_apply_lifo : forall es tail ps (bs : list (N * (aptr * Z))), ZLogCompress.allocs_only es ->
  (D17b.ASU.MokA.MokLogicA.nZA es <= length ps)%nat ->
  D17b.ASU.MokA.MokLogicA.log_apply (es ++ ZLogCompress.frees_of es ++ tail) ps bs
  = D17b.ASU.MokA.MokLogicA.log_apply tail (skipn (D17b.ASU.MokA.MokLogicA.nZA es) ps) bs.
Proof.
  induction es as [|e es IH]; intros tail ps bs HA Hn; cbn in *; [reflexivity|].
  apply Forall_cons_iff in HA as [He HA]. destruct e as [b r| tk'| b]; [| | destruct He].
  - destruct ps as [|p ps]; cbn in Hn; [lia|]. cbn. rewrite <- app_assoc. rewrite (IH ([ZHooksD.ZF b] ++ tail) ps) by (auto; lia).
    cbn. rewrite N.eqb_refl. reflexivity.
  - apply IH; [exact HA| exact Hn].
Qed.

Lemma log_apply_lifo_id : forall es ps (bs : list (N * (aptr * Z))), ZLogCompress.allocs_only es ->
  length ps = D17b.ASU.MokA.MokLogicA.nZA (es ++ ZLogCompress.frees_of es) ->
  D17b.ASU.MokA.MokLogicA.log_apply (es ++ ZLogCompress.frees_of es) ps bs = bs.
Proof.
  intros es ps bs HA Hl. rewrite nZA_app, nZA_frees_of, Nat.add_0_r in Hl.
  rewrite <- (app_nil_r (ZLogCompress.frees_of es)), (log_apply_lifo es [] ps bs HA ltac:(lia)).
  destruct (skipn (D17b.ASU.MokA.MokLogicA.nZA es) ps); reflexivity.
Qed.

Lemma sd_blocks_self : forall (d : DS), sd_blocks d (d_blocks d) = d.
Proof. intros d. destruct d; reflexivity. Qed.

                                                                                                                       
               
                                                                                                                       
Section Lib.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).

                                                                          
  Hypothesis HREQ : D17b.ASU.MokA.MokCapsA.REQ_ROOM REQOK.

  Lemma req_bounds_lifo : forall es, Forall ZLiftFacts.req_okT es ->
    Forall (fun e => match e with ZHooksD.ZA _ req => 1 <= req <= ArmSpec.LIBREQ_MAX | _ => True end)
           (es ++ ZLogCompress.frees_of es).
  Proof.
    intros es Hr. apply Forall_app. split.
    - eapply Forall_impl; [| exact Hr]. intros [b r|t|b]; cbn; tauto.
    - clear Hr. induction es as [|[b r|t|b] es IH]; cbn [ZLogCompress.frees_of]; [constructor| |exact IH| exact IH].
      apply Forall_app. split; [exact IH| repeat constructor].
  Qed.

  Theorem LIBF2_CAPS : D17b.ASU.MokA.MokPrimA.LIBF2 LOGOK D17b.ASU.MokA.MokCapsA.CAPS.
  Proof.
    intros Xdrv d es g k Hc H0 Hroom HA Hr Hn Hlog Htk Hk. rewrite Hlog. split.
    - apply (D17b.ASU.MokA.MokCapsA.ROOM_ok REQOK HREQ Xdrv [] d); [exact Hc| apply req_bounds_lifo; exact Hr|].
      pose proof (D17b.ASU.MokA.MokCapsA.capsp_blocks_len _ _ _ Hc) as Hbl. cbn [length] in Hbl.
      rewrite nZA_app, nZA_frees_of, nZA_same.
      unfold D17b.ASU.MokA.MokCapsA.LIBROOM, CapsD.LIB_CAP, RSimD.ARM_ROOM. lia.
    - intros ps Hlen. unfold D17b.ASU.MokA.MokPrimA.rplay. rewrite (log_apply_lifo_id es ps _ HA Hlen), sd_blocks_self.
      apply (D17b.ASU.MokA.MokCapsA.CAPS_VM_ok Xdrv [] d _ Hc); try reflexivity.
                                                                                                                      
      cbn [d_alloc_n sd_alloc_n]. rewrite Htk, ZLiftFacts.ticks_eq by lia.
      match goal with |- ?a <= ?b + _ => assert (Eab : a = b) by reflexivity; try rewrite Eab; lia end.
  Qed.
End Lib.
