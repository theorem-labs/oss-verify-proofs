(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Reindex.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipParams Require Import Spec Site Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipParams Require Selected.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzSetparamsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource Factor Handle Spatial.
Import Site.ShadowSite.

Section Site.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable depth : Z.
#[local] Abbreviation caller := (@entry ABase.alayout ABase.ablock).

Definition requires (t : caller) : Selected.requirements.
Proof.
  let facts := eval unfold pre in (@pre rc resv depth t) in
  lazymatch facts with
  | _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ ?rep /\ _ /\ ?base =>
    exact (Selected.needs rep
      (GzipRuntimePinAU.pin DAUSImg.psegsAUS AciLocaleSAU.LOCP_SAU (mem (r t)) (x4 (r t))) base)
  end.
Defined.

Definition split_fields (t : caller) :
    Selected.field_factor (image resv depth) (fun t : caller => t) requires t.
Proof.
  change (Factor.factor (Selected.represented (requires t)) (Spatial.holds (Resource.footprint
    (Resource.Build_resource (GzipState.Spec.fields DAUSImg.psegsAUS (ptr t) (stream t))
      (Handle.checked DAUSImg.psegsAUS (ptr t) 248))) (mem (r t)))).
  cbn [requires Selected.represented].
  unfold GzSetparamsSAU.gzsp_handleA, GzStateAU.gz_handle_invA. Fields.extract GzStateAU.gzrepA.
Defined.

Definition layout := Selected.layout (image resv depth) (fun t : caller => t) requires split_fields.
Definition provider := Selected.provider (image resv depth) (fun t : caller => t) requires.
Definition lift_site := Selected.lift_site (image resv depth) (fun t : caller => t) requires split_fields.
Definition lower_site := Selected.lower_site (image resv depth) (fun t : caller => t) requires split_fields.

Theorem specialize_site : Spec.contract (image resv depth) -> Spec.contract layout.
Proof.
  apply Selected.transport_site. intros t H.
  destruct (Selected.arguments requires t H) as (Pointer & Level & Strategy).
  destruct H as (P & Lv & St & Rep & Pin & Base).
  exact (conj Pointer (conj (proj1 P) (conj Level (conj Lv (conj Strategy (conj St
      (conj Rep (conj (proj1 Pin) Base)))))))).
Qed.
End Site.
