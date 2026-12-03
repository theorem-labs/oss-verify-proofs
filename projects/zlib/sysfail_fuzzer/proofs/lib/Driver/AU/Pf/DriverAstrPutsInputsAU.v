(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LibRepFullA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharFrameAU DriverAstrQueryAU
  DriverAstrRepAU PutsDriverAU PutsLookupAU SAU_A53_sites.

Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.

Lemma frame {rc : runConstT} resv : PutsDriverAU.FB47_stmt resv.
Proof. apply CharFrameAU.FB46_cl. Qed.

Lemma lookup {rc : runConstT} resv : PutsDriverAU.HG47_stmt resv LR HP AI.
Proof.
  apply PutsLookupAU.HG47_cl; [exact DriverAstrQueryAU.handle | exact DriverAstrRepAU.kinds |].
  intros F FB R d s m mx c lo mid sv ok sp bk aligned inv count df dk writes mono kept.
  split.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA;
      [exact count | exact df | exact writes | exact mono |].
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok bk)) as site.
    pose proof (QueryStackAU.v_belowA (arm_ctxA F FB) site) as below.
    change (V_A F + SAU_V_SIZE <= ac_lo F) in below.
    destruct ok as (_ & base & stack & _).
    cbn [disjoint_from fst snd]. unfold SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *. lia.
  - split; [exact (SAU_A53_sites.site_dfk53 LR HP AI F FB R d s m c mx ok inv dk kept) |].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact kept].
    intros a ha. right. exact ha.
Qed.
