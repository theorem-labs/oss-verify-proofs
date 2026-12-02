(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIKit ZArmsD ZArmsGen.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIKitLiftSA.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation MDPA := (DslMonad.MD ModelA.PStateA AsanCtrl.aptr zt zobj).

Definition hlinkA (w : option (N * handle zobj)) (d : DSA) : Prop :=
  forall slot e, w = Some (slot, e) -> e = nthN slot (d_h d) h_empty.

Lemma nst_hlinkA : forall d slot e g,
  ErrnoNISA.nstA d -> e = nthN slot (d_h d) h_empty -> h_p e = Some (ZO_gz g) -> ErrnoNIPrim.gnst g.
Proof.
  intros d slot e g Hn -> Hp Hm. destruct (Z.eq_dec (GzStateS.gz_again g) 0) as [E|E]; [exact E|].
  exfalso. apply Hn. exists slot, g. auto.
Qed.

Section Prims.
  Variable L : dsl_limits.

  Lemma md_rel2_hgetA : forall kind (P : DSA -> Prop), ErrnoNIKitSA.slotpA P ->
    ErrnoNISA.md_rel2A eq P (fun w d => P d /\ hlinkA w d)
      (@DslPrimD.dsl_hget ModelA.PStateA AsanCtrl.aptr zt zobj L kind) (@DslPrimD.dsl_hget ModelA.PStateA AsanCtrl.aptr zt zobj L kind).
  Proof.
    intros kind P HP. unfold DslPrimD.dsl_hget.
    eapply ErrnoNIKitSA.md_rel2_bindA; [exact (ErrnoNIPrimSA.md_blind_rel2A _ P (ErrnoNIPrimSA.md_blind_choiceA _) HP)|]. intros a b <-.
    apply ErrnoNIKitSA.md_rel2_pureA. intros d1 d2 Hd He. apply ErrnoNIKitSA.derr_invA in Hd.
    set (e := zt_errno (d_t d2)) in Hd. clearbody e. subst d2. cbn.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 a kind (d_h d1)) as [slot|]; cbn;
      (split; [reflexivity|]); (split; [reflexivity|]);
      (destruct He as [E|E]; [left; exact E| right; split; [exact E|]]).
    - intros s0 e0 H. injection H as <- <-. reflexivity.
    - intros s0 e0 H. discriminate H.
  Qed.
End Prims.

Section Arena.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable L : dsl_limits.

End Arena.

Section Output.
  Variables (get_so : ModelA.PStateA -> stdout_st) (set_so : stdout_st -> ModelA.PStateA -> ModelA.PStateA).
  Variable L : dsl_limits.

End Output.

Lemma md_rel2_hstoreA : forall slot kind (p : zobj) n,
  ErrnoNISA.md_rel2A eq (fun d => ErrnoNISA.nstA d /\ ErrnoNIPrim.pok (Some p)) (fun _ => ErrnoNISA.nstA)
    (@ZArmsGen.hstore ModelA.PStateA AsanCtrl.aptr slot kind p n) (@ZArmsGen.hstore ModelA.PStateA AsanCtrl.aptr slot kind p n).
Proof.
  intros slot kind p n. unfold ZArmsGen.hstore.
  exact (ErrnoNIPrimSA.md_rel2_sethA slot {| h_kind := kind; h_p := Some p; h_n := n |}).
Qed.

Lemma md_errno_ok_forgetA : forall slot,
  ErrnoNISA.md_errno_okA (@DslPrimD.modify ModelA.PStateA AsanCtrl.aptr zt zobj (fun d => sd_h d (DslZlibS.forget_slot slot (d_h d)))).
Proof.
  intros slot. unfold ErrnoNISA.md_errno_okA, DslPrimD.modify, DslZlibS.forget_slot.
  eapply ErrnoNIKitSA.md_rel2_monoA; [exact (ErrnoNIPrimSA.md_rel2_sethA slot h_empty)| | auto| auto].
  intros d H. split; [exact H|]. intros g E. cbn in E. discriminate E.
Qed.

Lemma md_errno_ok_hdropA : forall L kill kind, ErrnoNIPrimSA.kokA kill ->
  ErrnoNISA.md_errno_okA (@DslPrimD.dsl_hdrop ModelA.PStateA AsanCtrl.aptr zt zobj L kill kind).
Proof.
  intros L kill kind Hk. unfold ErrnoNISA.md_errno_okA, DslPrimD.dsl_hdrop.
  eapply ErrnoNIKitSA.md_rel2_bindA; [exact (ErrnoNIPrimSA.md_blind_rel2A _ _ (ErrnoNIPrimSA.md_blind_choiceA _) ErrnoNIKitSA.nst_slotpA)|].
  intros a a' <-. apply ErrnoNIKitSA.md_rel2_get_blindA; [intros d e; reflexivity|]. intros d.
  eapply ErrnoNIKitSA.md_rel2_monoA with (P := ErrnoNISA.nstA) (RA := eq) (Q := fun _ => ErrnoNISA.nstA);
    [| intros d' [_ H]; exact H| auto| auto].
  cbv beta. destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 a kind (d_h d)) as [slot|].
  - eapply ErrnoNIKitSA.md_rel2_bindA; [exact (ErrnoNIPrimSA.md_errno_ok_hclearA kill slot Hk)|]. intros [] [] _.
    apply ErrnoNIKitSA.md_rel2_retA; auto.
  - apply ErrnoNIKitSA.md_rel2_retA; auto.
Qed.

Section ArmsD.
  Variable dmalloc : Z -> Monad.M ModelA.PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M ModelA.PStateA unit.

  Lemma md_errno_ok_keepDA :
    ErrnoNIPrimSA.kokA (DslZlibDS.z_killS (@ZArmsD.zkillD_def ModelA.PStateA AsanCtrl.aptr dmalloc dfree) (@ZArmsD.zkillD_inf ModelA.PStateA AsanCtrl.aptr dmalloc dfree)
                           (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr dmalloc dfree)) ->
    forall kind p, ErrnoNISA.md_errno_okA (@ZArmsD.keepD ModelA.PStateA AsanCtrl.aptr dmalloc dfree kind p).
  Proof.
    intros Hk kind p. unfold ErrnoNISA.md_errno_okA, ZArmsD.keepD.
    destruct p as [|b p']; [apply ErrnoNIKitSA.md_rel2_retA; auto|]. cbv zeta.
    eapply ErrnoNIKitSA.md_rel2_bindA; [exact (ErrnoNIPrimSA.md_blind_rel2A _ _ (ErrnoNIPrimSA.md_blind_dupA dmalloc _ _ _) ErrnoNIKitSA.nst_slotpA)|].
    intros q q' <-. destruct q as [bs|]; [| apply ErrnoNIKitSA.md_rel2_retA; auto].
    eapply ErrnoNIKitSA.md_rel2_bindA with (RA := eq) (Q := fun _ => ErrnoNISA.nstA).
    - eapply ErrnoNIKitSA.md_rel2_monoA; [exact (ErrnoNIPrimSA.md_rel2_hputA _ _ kind _ _ Hk)| | auto| auto].
      intros d H. split; [exact H|]. intros g E. unfold obj_of_kind in E. destruct (kind =? K_ZBUF); discriminate E.
    - intros ? ? _. apply ErrnoNIKitSA.md_rel2_retA; auto.
  Qed.
End ArmsD.
