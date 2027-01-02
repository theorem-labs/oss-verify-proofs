(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD OIdef DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma slot_in_range_W (h : list (handle zobj)) i o : h_p (nthN i h h_empty) = Some o -> (N.to_nat i < length h)%nat.
Proof.
  intros Hp. destruct (Nat.lt_ge_cases (N.to_nat i) (length h)) as [Hi|Hi]; [exact Hi|].
  rewrite nthN_nth, (LibInvD.nth_oob h (N.to_nat i) h_empty Hi) in Hp. discriminate Hp.
Qed.

 
Lemma WQG_libinvD : forall OI : zobj -> Prop, (forall o, OI o -> OIdef.OI_D o) ->
  forall d : DS, LibInvD.libinvD OI d -> DinvLift.WQG d.
Proof.
  intros OI HOI d (P & O & S & B) i g Hp M.
  pose proof (slot_in_range_W (d_h d) i _ Hp) as Hi.
  assert (H1 : OI (ZO_gz g)).
  { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
  pose proof (HOI _ H1) as H2. apply (proj1 (OIdef.OI_D_gz g)) in H2.
  destruct H2 as (_ & [(_ & _ & W & _)|(MW & _)] & _); [exact W|].    
  exfalso. rewrite M in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia.
Qed.

 
Lemma UIG_libinvD : forall OI : zobj -> Prop, (forall o, OI o -> OIdef.OI_D o) ->
  forall d : DS, LibInvD.libinvD OI d -> DinvLift.UIG d.
Proof.
  intros OI HOI d (P & O & S & B) i g Hp M.
  pose proof (slot_in_range_W (d_h d) i _ Hp) as Hi.
  assert (H1 : OI (ZO_gz g)).
  { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
  pose proof (HOI _ H1) as H2. apply (proj1 (OIdef.OI_D_gz g)) in H2.
  destruct H2 as (_ & [(_ & _ & _ & U & _)|(MW & _)] & _); [exact U|].
  exfalso. rewrite M in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia.
Qed.

 
Lemma WBG_libinvD : forall OI : zobj -> Prop, (forall o, OI o -> OIdef.OI_D o) ->
  forall d : DS, LibInvD.libinvD OI d -> DinvLift.WBG d.
Proof.
  intros OI HOI d (P & O & S & B) i g Hp M.
  pose proof (slot_in_range_W (d_h d) i _ Hp) as Hi.
  assert (H1 : OI (ZO_gz g)).
  { rewrite nthN_nth in Hp. apply (proj1 (Forall_forall _ _) O (nth (N.to_nat i) (d_h d) h_empty)); [apply nth_In; exact Hi| exact Hp| reflexivity]. }
  pose proof (HOI _ H1) as H2. apply (proj1 (OIdef.OI_D_gz g)) in H2.
  destruct H2 as (_ & [(_ & _ & _ & _ & W & _)|(MW & _)] & _); [exact W|].    
  exfalso. rewrite M in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia.
Qed.
