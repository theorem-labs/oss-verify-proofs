(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA InflateCopyBodyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameKitSA InitCallerFrames14A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require NewStreamStateA.
Import ListNotations. Local Open Scope Z_scope.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.MutateAllocationA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.
Local Notation wz := (Z_to_bv 64).
Section Refused.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem skip : Alloc.after_grant resv false.
Proof.
  intros F FB sv R d0 dy s m0 mx cx bit mode bs n off len mask pv raw fr fc la lb er dz sz Rz ms
    pre cap round opened grown post.
  pose proof pre as ((ctx & fp & _) & (_ & progress & _) & _ & _ & _ & closed & frame & fake & kept & _).
  pose proof ctx as (ok & top & block & count & _).
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  destruct (Alloc.Frame.pack _ _ _ _ _ frame) as (lo & mid & df).
  unfold Alloc.Grant.post in post. rewrite Z.sub_0_r in post.
  destruct post as (y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mz & -> & common & hull & step).
  cbn [fst snd] in *. destruct step as (-> & -> & vat & chain & scratch & heap & original).
  pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & above & pres & _).
  assert (save:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.InitCallerFrames14A.above F mx mz)
    by (intros B cs low high cell;now apply above).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.InitCallerFrames14A.keep F FB R dy s mx mz cx la lb er lo mid sv LR
     ok top block count opened save pres df fake) as (framez & fakez & keepz).
  pose proof (NewStreamStateA.refused (arm_ctxA F FB) dy s sz R Rz mx mz cx la lb er (ac_s1 F) site opened grown hull common vat chain scratch heap original) as returned.
  pose proof (C.presFA_trans23 AI _ _ _ _ _ kept keepz) as kept0.
  assert (current:MemInvA LR HP AI (arm_ctxA F FB) Rz dy sz mz) by (exists cx,la,lb,er;exact returned).
  replace (ret_pc (wz Alloc.returned)) with (wz Alloc.returned) by (apply bv_eq;vm_compute;reflexivity).
  apply (C.implMDA_run23 Rz _ (fun d:DS=>(DSL_SKIP,d)));[intros;reflexivity|].
  unfold Alloc.returned. zstep. if_true.
  apply ExecF.evtF_done. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le _ _ _ grown)|].
  lazymatch goal with |- arm_postSA _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?ms =>
    assert (end_state:Alloc.final F FB Rz d0 m0 sv (DSL_SKIP,dy) sz Rz ms);
    [eapply Alloc.Miss.finish;first [eassumption|reflexivity]|exact (proj2 end_state)] end.
Qed.
Theorem through : Alloc.after_grant resv true -> Alloc.remaining resv.
Proof. intros yes [];[exact yes|exact skip]. Qed.
End Refused.
