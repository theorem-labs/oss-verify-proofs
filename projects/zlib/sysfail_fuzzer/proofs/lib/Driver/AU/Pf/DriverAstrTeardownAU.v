(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseCombined.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LawsGlueAU DriverRuntimeKitA DriverDispatchA
  DriverCloseDepthA GzipInitializeAU GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrKillAU DriverAstrCloseSiteAU
  CoreCallsAU GzipWriterCompressionAU TeardownProofAU.
Local Open Scope Z_scope.

Section Driver.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
Local Notation ordinary := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full.

Definition clear_law : Prop :=
  ltac:(let T := type of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_clearA _ _ laws) in
        let wrapped := eval pattern ordinary in T in
        lazymatch wrapped with ?body _ => exact (body LR) end).
Lemma clear : clear_law.
Proof.
  intros m d ps LA LBL i [library buffer] removed.
  split; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_clearA _ _ laws);eassumption|exact buffer].
Qed.

Definition close := CloseCombined.close resv (GzipWriterCompressionAU.remaining resv)
  (GzipInitializeAU.initialize resv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitNativeA.initialize resv)).

Local Ltac discharge :=
  first [DriverAstrCallsAU.operation_frame | CoreCallsAU.operation_cell
        |exact DriverAstrRepAU.kinds |exact clear |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_hp_noneA _ _ laws)
        |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_aci
        |solve [intros m valid; exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original m valid))]
        |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok |solve [pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.room;lia]
        |exact (DriverAstrKillAU.deflate resv) |exact (DriverAstrKillAU.inflate resv)
        |exact (DriverAstrCloseSiteAU.close resv close)].

Local Notation kd := (ZArmsModelSA.ZKDA resv).
Local Notation ki := (ZArmsModelSA.ZKIA resv).
Local Notation kg := (ZArmsModelSA.ZKGA resv).

Lemma first_body : TeardownBodiesAU.frag_TD1_body_stmtSAU resv kd ki kg LR HP AI kit.
Proof.
  eapply TeardownProofAU.frag_TD1_body_proofSAU with (GZCLOSE_STACK_SAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth); discharge.
Qed.

Lemma second_body : TeardownBodiesAU.frag_TD2_body_stmtSAU resv kd ki kg LR HP AI kit.
Proof.
  eapply TeardownProofAU.frag_TD2_body_proofSAU with (GZCLOSE_STACK_SAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth); discharge.
Qed.
End Driver.
