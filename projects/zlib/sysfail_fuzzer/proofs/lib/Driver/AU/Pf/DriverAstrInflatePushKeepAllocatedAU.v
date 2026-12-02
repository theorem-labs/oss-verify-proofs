(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepOutcomeAU DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AcquireHeadA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU InflatePushKeepTrackerA InflatePushKeepOutcomeA.
Module Track := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushKeepTrackerA.
Module Result := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP RuntimeInsertionA DriverRuntimeKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
Import ListNotations. Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Lemma before_insertion {rc:runConstT} old F R (before d:DS) (s:PStateA) m c p A bs LA LBL er tab :
 let n:=zlength bs in let head:=(p,A,16+n)::LA in
 Result.active old before (pws c) -> 0<n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo (lr tab) hp AI F R d s m c head LBL er -> lr tab m before (pws c) LA LBL ->
 d_h d=d_h before -> d_t d=d_t before -> bytes_at psegsAUS m (A+16) (to_bytes bs) ->
 A+16<>old /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo (DriverAstrInflatePushKeepSupportAU.pending old bs (A+16)) hp AI F R d s m c head LBL er.
Proof.
 intros n head (aligned & j & z & ist & small & word & stream) positive (V & rel & wf & ch & scratch & heap & rep & tail) oldrep dh dt data.
 destruct oldrep as [oldrep string]. pose proof oldrep as (_ & _ & _ & _ & _ & len & _).
 pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireHeadA.fresh_payload AI F R (psa_m s) m (p,A,16+n) LA LBL m before (pws c) tab n heap oldrep len positive (Z.le_refl _)) as (apart & words).
 assert (tracked:Track.tracks old before (pws c) LA tab)
   by (eapply Track.of_selected;first [exact oldrep|exact small|exact word|exact stream|exact aligned]).
 split;[intros duplicate;apply (words j small ltac:(rewrite stream;discriminate));now rewrite word|].
 do 6 (split;[eassumption|]). split;[|exact tail]. exists tab. split;[exact rep|]. split.
 - exists (p,A,16+n). split;[|split;[reflexivity|apply Z.le_refl]]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.pay_arenaA,head. cbn [length].
   replace (S (length LA)-4)%nat with (S (length LA-4)) by lia. now left.
 - split;[exact data|]. split;[rewrite dt;exact apart|split;[unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferPendingAU.distinct;rewrite dh;exact words|]].
   eapply (Track.vm _ before);[exact dh|exact dt|]. apply (Track.grant _ _ _ _ _ _ _ _ oldrep tracked).
Qed.
