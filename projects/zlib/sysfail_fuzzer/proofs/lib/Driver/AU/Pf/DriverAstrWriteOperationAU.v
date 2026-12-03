(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrQueryAU DriverAstrWriteDriverAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require stage_siteSA_stmt stage_siteSA_io_proof GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU HgetCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU PublicWriteBindingAU GzipErrorResultAU DriverAstrWriteDriverAU SAU_A44_write_defs SAU_A44_write_pre SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA GzRhinvCAU LibRepA LibLawsStateA LibRepAP PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Operation.
  Context {rc : runConstT}.
  Local Notation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation gd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  Local Notation gi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  Local Notation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Local Ltac dsl := rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity.
  Theorem write resv (compress : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.compress resv) (initialize : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.initialize resv)
      (diagnostic : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipErrorResultAU.either_allocation resv) : DriverAstrOperationsAU.operation resv 44%N.
  Proof.
    apply DriverAstrWriteDriverAU.sa44_armx; first [DriverAstrCallsAU.operation_frame|operation_cell|exact DriverAstrRepAU.kinds|exact DriverAstrQueryAU.handle|exact DriverAstrWriteLawsAU.stage|exact DriverAstrCallsAU.literal|exact DriverAstrWriteLawsAU.slot|exact DriverAstrWriteLawsAU.blocks
      |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PublicWriteCallAU.call resv compress initialize diagnostic)|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_pre.write_aci44;first [dsl|operation_cell]|reflexivity].
  Qed.
End Operation.
