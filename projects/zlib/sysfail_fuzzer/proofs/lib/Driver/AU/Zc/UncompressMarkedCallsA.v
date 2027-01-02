(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require ReleaseInflateCombined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi Require A_infwMsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aProofF Ck6aNcF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinFW A_uwFromWinF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcUwGDBA UncompressDecodeLayoutA UncompressWindowStmtA UncompressInflateStmtAE ZcHpA
  ZcInfRStmtAE ZcInfSStmtAE ZcInfWStmtAE ZcInfRtopFAE ZcInfStopFAE ZcInfWJFAE ZcInfTopAE.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.

Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressDecodeLayoutA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientHeapAU UncompressMarkedRuntimeA UncompressModesA UncompressInitA UncompressInitStmtA UncompressEndStmtA UncompressHookStmtA ZcHkStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
Module R := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressMarkedRuntimeA.
Module Alloc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module Img := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.
Section Decode.
  Context {rc : runConstT}.
  Variable reservations : list (Z * Z).
  Variable entry : word -> option byte.
  Local Notation AI := (CompressClientHeapAU.allocator entry).
  Local Notation known := (CompressClientShadowAU.keep entry).
  Lemma heap : forall layout fp st b m, Alloc.AHEAP AI layout fp st b m <->
    Alloc.AHEAP I.AI_SA layout fp st b m /\ known m.
  Proof. intros; reflexivity. Qed.
  Lemma writable m m' : known m -> Frame.wmono Img.asegs m m' -> known m'.
  Proof. intros H W. eapply CompressClientShadowAU.keep_trans; [exact H|apply CompressClientShadowAU.keep_of_wmono; exact W]. Qed.
  Local Ltac runtime :=
    first [ assumption | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcLoop.dispatch_okc | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcCall.entryc
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi.A_infwMsgA.msgv_okA | exact (R.release AI known heap writable) | exact (R.flag AI known eq_refl heap)
          | exact (R.shadow AI known eq_refl heap writable) | exact (R.blocks AI known heap) | exact (R.heap_blocks AI known heap) | exact (R.geometry AI known heap) | exact Layout.errno
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinFW.auwA_enterW_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwFromWinF.auwA_from_win_ok
          | exact (R.stack0 AI known heap writable)
          | solve [ intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aNcF.adler32_run6aF_nc_ok fx) ]
          | solve [ intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aProofF.crc32_run6aF_ok fx) ] ].

  Lemma sync : ZcInfSStmtAE.inflate_S_stmtZA AI reservations.
  Proof. apply ZcInfStopFAE.inflate_S_okZF; runtime. Qed.

  Lemma loop : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflLoopTH6a.loop_stmtATH fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI).
  Proof. intros fx. apply (R.loop AI known eq_refl heap fx). exact (@UncompressModesA.loopTH_Z fx rc). Qed.

  Lemma ordinary : ZcInfRStmtAE.inflate_R_stmtZA AI reservations.
  Proof. apply ZcInfRtopFAE.inflate_R_okZF; first [exact loop|runtime]. Qed.

  Lemma update : UncompressWindowStmtA.uwc_stmtZA AI reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcUwGDBA.uwc_okZA; [exact Layout.tables|intros l r st bs m c p n [raw _] member; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitLayoutA.fake l r st bs m c p n raw member)]. Qed.

  Lemma window : ZcInfWStmtAE.inflate_W_stmtZA AI reservations.
  Proof. apply ZcInfWJFAE.inflate_W_ZA; first [exact update|exact loop|runtime]. Qed.

  Lemma decode : UncompressInflateStmtAE.inflate_zcA AI reservations.
  Proof. apply ZcInfTopAE.inflate_zc_okA; [exact ordinary|exact sync|exact window]. Qed.
  Lemma initialize : UncompressInitStmtA.inflateInit__zcA AI reservations.
  Proof. apply UncompressInitA.inflateInit__zcA_ok; first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok | exact Layout.errno | exact (CompressClientHeapAU.free_stdout entry)]. Qed.

  Lemma finish : UncompressEndStmtA.inflateEnd_hkA AI reservations ZcHkStmtA.HKA_ZC ZHooksD.req_zc.
  Proof. apply ReleaseInflateCombined.finish; first [exact Layout.errno | exact (CompressClientHeapAU.free_stdout entry)]. Qed.
End Decode.
