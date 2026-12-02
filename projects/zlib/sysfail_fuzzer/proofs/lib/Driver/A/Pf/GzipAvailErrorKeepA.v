(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzRepsCA GzStateKeepA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Import ListNotations. Local Open Scope Z_scope.
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation wz:=(Z_to_bv 64).
Lemma represented (table:N->option (AsanCtrl.aptr*Z*Z)) lb lib fk p g m mf :
  rep m table p g -> gz_in_heapA table g lib -> wmono psegsAS m mf ->
  (forall id b n,In (ABase.mkABlock (ABase.ABHeap id) b n) (GzCallA.gz_blocksA lb lib fk) ->
    0<n /\ (forall a,b<=a<b+n -> mf (wz a)=m (wz a) /\ mf (wz (shadow_of a))=m (wz (shadow_of a)))) ->
  rep mf table p g.
Proof.
  intros old owned mono regions.
  assert (block:forall x k,table x=Some k -> In k lib -> 0<ab3_size k /\
    forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mf (wz a)=m (wz a) /\ mf (wz (shadow_of a))=m (wz (shadow_of a))).
  { intros x [[id b] n] _ listed. apply (regions id b n). unfold GzCallA.gz_blocksA.
    apply in_or_app;left;apply (in_map GzCallA.to_ablockS (lb++lib) (id,b,n));apply in_or_app;right;exact listed. }
  pose proof old as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & hit & ptr & size) & _).
  assert (self_own:In self lib) by (eapply GzStateA.gz_in_heapA_blk;[exact owned|left;reflexivity|exact hit]).
  pose proof (proj2 (block _ _ hit self_own)) as handle;rewrite ptr in handle.
  assert (keep:GzStateA.gz_keepA table p g m mf).
  { split.
    - intros a [inside|(id & k & member & _ & lookup & inside)].
      + apply handle;lia.
      + eapply (proj2 (block _ _ lookup (GzStateA.gz_in_heapA_blk table g lib id k owned member lookup)));exact inside.
    - intros id k member lookup. destruct (block _ _ lookup (GzStateA.gz_in_heapA_blk table g lib id k owned member lookup))
        as (positive & retained). apply retained;lia. }
  eapply GzStateA.gzrepA_agree;try solve [exact old|exact keep|exact mono|intros;reflexivity].
  - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
  - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
Qed.
