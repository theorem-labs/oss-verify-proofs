(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipFreshHeapGap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputTableInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserWindowGrant UncompressDecodeLayoutA GzipUserWindowStatement GzipUserStatement ZcHpA
  GzipUserZcInfRStmtAE GzipUserZcInfSStmtAE GzipUserZcInfWStmtAE GzipUserZcInfRtopFAE GzipUserZcInfStopFAE GzipUserZcInfWJFAE GzipUserZcInfTopAE.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.

Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressDecodeLayoutA.

Section Decode.
  Context {rc : runConstT}.
  Variable reservations : list (Z * Z).
  Local Notation AI := I.AI_SA.
  Local Ltac runtime :=
    first [ assumption | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcLoop.dispatch_okc | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcCall.entryc
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi.A_infwMsgA.msgv_okA | exact F.gzv_frel_SA | exact F.gzv_fake_flag_SA
          | exact Layout.shadow | exact Layout.blocks | exact Layout.heap_blocks | exact Layout.geometry | exact Layout.errno
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinFW.auwA_enterW_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwFromWinF.auwA_from_win_ok
          | solve [ rewrite I.AI_SA_E; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.stack_malloc_occ6a_0 ]
          | solve [ intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aNcF.adler32_run6aF_nc_ok fx) ]
          | solve [ intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aProofF.crc32_run6aF_ok fx) ] ].

  Lemma sync : GzipUserZcInfSStmtAE.inflate_S_stmtZA AI reservations.
  Proof. apply GzipUserZcInfStopFAE.inflate_S_okZF; runtime. Qed.

  Variable loop : forall fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState, @GzipOutputTableInputAU.native_loop fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ AI).
  Lemma ordinary : GzipUserZcInfRStmtAE.inflate_R_stmtZA AI reservations.
  Proof. apply GzipUserZcInfRtopFAE.inflate_R_okZF; runtime. Qed.

  Lemma update : GzipUserWindowStatement.uwc_stmtZA AI reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.GzipUserWindowGrant.uwc_okZA; [exact Layout.tables|exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzipInitLayoutA.fake | intros; eapply GzipFreshHeapGap.input_gap; [rewrite <- I.AI_SA_E | | |]; eassumption]. Qed.

  Lemma window : GzipUserZcInfWStmtAE.inflate_W_stmtZA AI reservations.
  Proof. apply GzipUserZcInfWJFAE.inflate_W_ZA; first [exact update|runtime]. Qed.

  Lemma decode : GzipUserStatement.inflate_zcA AI reservations.
  Proof. apply GzipUserZcInfTopAE.inflate_zc_okA; [exact ordinary|exact sync|exact window]. Qed.
End Decode.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserModes.
Theorem complete {rc : runConstT} reservations :
  GzipUserStatement.inflate_zcA I.AI_SA reservations.
Proof. apply decode. intros fx. exact (@GzipUserModes.run fx rc). Qed.
