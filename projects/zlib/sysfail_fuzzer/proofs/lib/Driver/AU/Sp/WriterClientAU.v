(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Definition GZA_ACLIENT_RELIST (aclientS : list ABase.ablock -> Z -> Z -> Prop) : Prop :=
  forall (LB LBL LBL' : list ablk3) (FK : list ABase.ablock) (sp a : Z),
    aclientS (GzCallAU.gz_blocksA LB LBL FK) sp a ->
    (forall k, In k LBL -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> In k LBL') ->
    aclientS (GzCallAU.gz_blocksA LB LBL' FK) sp a.

Lemma aclient_addr_relistA {rc : runConstT} : forall CI, GZA_ACLIENT_RELIST (AMalloc_iface.aclient_addr CI).
Proof.
  intros CI LB LBL LBL' FK sp a H KP. unfold AMalloc_iface.aclient_addr in *.
  destruct H as [H | [H | [H | H]]].
  - left. exact H.
  - right. left. exact H.
  -
    right. right. left. unfold ABase.in_block in H |- *.
    destruct H as (b & Hin & Hr). unfold GzCallAU.gz_blocksA in Hin |- *.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + apply in_map_iff in Hin. destruct Hin as (k & Ek & Hk). subst b.
      apply in_app_or in Hk. destruct Hk as [Hk | Hk].
      * exists (GzCallAU.to_ablockS k). split; [| exact Hr].
        apply in_or_app. left. apply in_map. apply in_or_app. left. exact Hk.
      * exists (GzCallAU.to_ablockS k). split; [| exact Hr].
        apply in_or_app. left. apply in_map. apply in_or_app. right.
        apply (KP k Hk). exact Hr.
    + exists b. split; [apply in_or_app; right; exact Hin | exact Hr].
  -
    right. right. right. destruct H as (a' & H & E). exists a'. split; [| exact E].
    destruct H as [H | [H | H]]; [left; exact H | right; left; exact H |].
    right. right. unfold ABase.in_fake in H |- *.
    destruct H as (cls & A & n & Hin & Hr). exists cls, A, n. split; [| exact Hr].
    unfold GzCallAU.gz_blocksA in Hin |- *. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + exfalso. apply in_map_iff in Hin. destruct Hin as (k & Ek & _).
      unfold GzCallAU.to_ablockS in Ek. discriminate Ek.
    + apply in_or_app. right. exact Hin.
Qed.
