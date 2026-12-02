(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA PinnedGzipCloseAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrRepAU DriverAstrCallsAU
  DriverAstrPutsInputsAU DriverAstrPutsReportAU DriverAstrPutsSiteAU PutsDriverAU PutsLengthAU PutsNoteAU.

Theorem operation {rc:runConstT} resv
    (compress:PinnedGzipCloseAU.compress resv) (initialize:PinnedGzipCloseAU.initialize resv) :
  DriverAstrOperationsAU.operation resv 47%N.
Proof.
  unfold DriverAstrOperationsAU.operation.
  eapply PutsDriverAU.sa47_core with (LOCPS:=AciLocaleSAU.LOCP_SAU) (kC:=0%Z) (kP:=8%Z) (kN:=1%Z)
    (CS47:=DriverAstrPutsSiteAU.owned) (PS47:=DriverAstrPutsReportAU.filed) (E47:=DriverAstrPutsReportAU.opened).
  - reflexivity.
  - unfold PutsDriverAU.KROOM47_stmt;lia.
  - apply DriverAstrPutsInputsAU.frame.
  - apply DriverAstrPutsInputsAU.lookup.
  - exact (DriverAstrPutsSiteAU.string resv).
  - exact (DriverAstrPutsSiteAU.puts resv compress initialize).
  - apply PutsLengthAU.length_call.
  - apply DriverAstrPutsReportAU.prepare.
  - apply DriverAstrPutsReportAU.query.
  - apply PutsNoteAU.NOTE47_cl;first [exact DriverAstrCallsAU.literal|lia].
  - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep.
  - exact (FrameAlignment.AU.arm_frame_aligned DriverAstrRepAU.rep OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA).
Qed.
