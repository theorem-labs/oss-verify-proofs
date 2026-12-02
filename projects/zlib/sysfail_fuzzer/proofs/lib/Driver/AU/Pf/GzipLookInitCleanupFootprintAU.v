(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapKeepA GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipLookInitFoldAU GzipLookInitMissingGrowthAU LookBufferReleaseAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module K:=GzipLookInitMissingGrowthAU. Module Free:=LookBufferReleaseAU.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation name r:=(option_map fst r).
Local Notation window d lib p g:=(fun a=>gzfpA (tab d lib) p g a \/ GzReadP.no_buf a).

Lemma id_older (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lib id (k:(AsanCtrl.aptr*Z*Z)%type) :
  GzCallAU.gz_ids_okA (d_blocks d) (d_alloc_n d) -> lbl_relA (d_blocks d) lib ->
  tab d lib id=Some k -> Z.of_N id<d_alloc_n d.
Proof.
  intros [ids _] relation hit;pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation hit) as known.
  apply GzLiftSeqP.gzl_lookup_in in known. rewrite Forall_forall in ids;exact (ids _ known).
Qed.

Theorem joined {rc:runConstT} {A B:Type} resv D T L R Ri Rx m mi mx st si sx d di dx lb lib libi fk ra sp tp fc fci fcx lo topB p g
    (ri:option (N*A)) (ro:option (N*B)) i ni o no :
  let h:=K.temporary ri ro g in
  0<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo topB -> gz_in_heapA (tab d lib) g (lb++lib) ->
  gz_in g=None -> gz_out g=None ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m si di mi libi fci topB Ri ->
  GzipDecompGrowth.grew d di g h -> incl (gz_blks g) (gz_blks h) ->
  (forall id,In id (K.ids ri) \/ In id (K.ids ro) -> d_alloc_n d<=Z.of_N id) ->
  (forall id k,tab d lib id=Some k -> tab di libi id=Some k) ->
  Free.pointer (name ri) di libi i ni -> Free.pointer (name ro) di libi o no ->
  d_blocks dx=d_blocks d ->
  F.post D sp tp L Ri lb libi fk (fun a=>p<=a<p+248 \/ Free.window (name ri) i ni a \/ Free.window (name ro) o no a) lo mi sx dx mx lib fcx topB Rx ->
  F.post D sp tp L R lb lib fk (window d lib p g) lo m sx dx mx lib fcx topB Rx.
Proof.
  intros h depth entry own emptyi emptyo prefix growth incl_ fresh grow inp out dback cleanup.
  pose proof entry as [(_ & relation & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  assert (old:forall id,In id (gz_blks g) -> Z.of_N id<d_alloc_n d).
  { intros id listed;destruct (proj1 (proj2 own) id listed) as (k & hit & _).
    eapply id_older;[exact ids|exact relation|exact hit]. }
  assert (self:Z.of_N (gz_self g)<d_alloc_n d) by (apply old;now left).
  assert (outer:F.post D sp tp L Ri lb libi fk (window di libi p h) lo mi sx dx mx lib fcx topB Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact cleanup|].
    intros x [header|[inwin|outwin]];left;[now left|right|right].
    - destruct ri as [[bi bytes]|];[destruct inp as [pid mapped]|contradiction].
      exists bi,(pid,i,ni);split;[apply (K.names _ _ _ _ emptyi emptyo);right;left;now left|].
      split;[intros eq;pose proof (fresh bi (or_introl (or_introl eq_refl)));change (bi=gz_self g) in eq;rewrite eq in H;lia|exact (conj mapped inwin)].
    - destruct ro as [[bo bytes]|];[destruct out as [pid mapped]|contradiction].
      exists bo,(pid,o,no);split;[apply (K.names _ _ _ _ emptyi emptyo);right;right;now left|].
      split;[intros eq;pose proof (fresh bo (or_intror (or_introl eq_refl)));change (bo=gz_self g) in eq;rewrite eq in H;lia|exact (conj mapped outwin)]. }
  eapply (proj1 (GzipLookInitFoldAU.joined resv D T L R Ri Rx m mi mx st si sx d di dx lb lib libi lib fk lo topB ra sp tp fc fci fcx p g h g
      depth entry own prefix growth incl_ grow outer _ _)).
  Unshelve.
  - intros id e k before after at0;rewrite dback in after.
    destruct (LibBlkMapKeepA.lookup_bmapA _ _ _ _ relation after) as (k0 & found & _).
    rewrite (grow _ _ found) in at0;injection at0 as <-;eapply bmapA_In;exact found.
  - intros id _ member;destruct (proj1 (proj2 own) id member) as (k & mapped & _). rewrite dback,(grow _ _ mapped);exact mapped.
Qed.
