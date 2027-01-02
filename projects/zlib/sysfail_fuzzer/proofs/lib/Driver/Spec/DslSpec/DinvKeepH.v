(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvKeepD DinvKeepW DinvKeepS DinvKeepZ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma hgetok_J : forall kind, JAt 0 (dsl_hget (St:=PState) (ptr:=bptr) (T:=zt) (H:=zobj) Lz kind)
  (fun w => forall slot e, w = Some (slot, e) -> 0 <= h_n e < 2^64 /\
     (forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)) /\
     (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g)).
Proof.
  intros kind d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (choice_J _ d0 Hd Ho)|]. intros start.
  apply dT_pure. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64
                            /\ (forall o, h_p (nthN slot (d_h d1) h_empty) = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o))
                            /\ (forall g, h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g)).
  { intros slot.
    assert (O : forall g, h_p (nthN slot (d_h d1) h_empty) = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g)
      by (intros g E; exact (O1 slot g E)).
    rewrite nthN_nth in O |- *.
    destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| Edf].
    - split; [exact (proj2 (proj1 (Forall_forall _ _) (vw_h _ (di_wf _ D1)) _ Hin))|]. split; [| exact O].
      intros o E. pose proof (proj1 (Forall_forall _ _) (di_bytes _ D1) _ Hin) as HB. unfold hbytes_ok in HB. rewrite E in HB.
      destruct o as [bs|bs|z ds|z st|g|fd]; cbn; [apply HB; left; reflexivity| apply HB; right; reflexivity| constructor| constructor| constructor| constructor].
    - rewrite Edf in O |- *. split; [cbn; lia|]. split; [intros o E; discriminate E| exact O]. }
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| exact M1]. intros slot' e E. inversion E; subst. apply HE.
  - split; [| exact M1]. intros slot' e E. discriminate.
Qed.



Lemma stepWK_at : forall {A B} (m : MDP A) (g : A -> MDP B) j k (d0 d1 : DS) (V : A -> Prop) (Q : B -> DS -> Prop),
  WK k d0 d1 -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJ j d1 d) -> KB m ->
  (forall a d2, V a -> WK (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q (W1 & E1) Hj Hm HB Hg. pose proof W1 as ((D1 & O1 & F1) & R & Hk).
  eapply dT_bind; [apply dT_and; [exact Hm| eapply dT_conseq; [exact (HB (d_blocks d1, d_t d1))| intros d ->; reflexivity| intros a d E; exact E]]|].
  intros a. apply dT_at. intros d [[Va M2] E2].
  apply Hg; [exact Va|]. split; [split; [exact (MJ_trans k j d0 d1 d (proj1 W1) M2 Hk Hj)| split; [exact R| lia]]| congruence].
Qed.
