(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
Import ListNotations.
Open Scope Z_scope.

 
Definition hfp (t : DslZlibS.zt) (LA : list block) (HA : Z -> option Z) (h : Z) (x : Z) : Prop :=
  exists g, In (h, g) (DslZlibS.zt_heads t) /\ exists r, In r (ZtRepP.head_ranges HA (h, g)) /\ fst r <= x < fst r + snd r.

Lemma tfp_t_ok : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
    DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t ->
    ZtRepP.tfp t' LA HA a -> ZtRepP.tfp t LA HA a.
Proof.
  intros t t' LA HA a _ _ Eh Ei H.
  assert (VR : forall e, ZtRepP.view_ranges HA t' e = ZtRepP.view_ranges HA t e).
  { intros [id b]. unfold ZtRepP.view_ranges. rewrite Eh. reflexivity. }
  unfold ZtRepP.tfp, ZtRepP.trep_ranges in *. rewrite (flat_map_ext _ _ VR), Ei, Eh in H. exact H.
Qed.

Lemma hfp_tfp_ok : forall t LA HA h a, hfp t LA HA h a -> ZtRepP.tfp t LA HA a.
Proof.
  intros t LA HA h a (g & Hg & r & Hr & Ra). right. exists r. split; [| exact Ra].
  unfold ZtRepP.trep_ranges. apply in_or_app. right. apply in_or_app. right.
  apply in_flat_map. exists (h, g). split; [exact Hg| exact Hr].
Qed.
