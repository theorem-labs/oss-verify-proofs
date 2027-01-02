(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcLoop InfcCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi Require A_infwMsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPA A_infwSStmt A_infwStop A_infwRStmt A_infwRtop A_updwinFW A_uwFromWinF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a InflHdLoopATH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflatePushHeaderModesA A_infwHStop A_infwHSStmt A_infwHRtop A_infwHRStmt
  A_infwWStmt A_infwWtop A_infwHWStmt A_infwHWtop A_infwHtop A_infwTop A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aNcF Ck6aProofF.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressModesA UncompressDecodeLayoutA ZcHpA.

Module Instance := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressDecodeLayoutA.
Module Runtime := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FakeHeapAU.

Section PersistentStream.
  Context {rc : runConstT}.

  Lemma loop (fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState) :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflLoopTH6a.loop_stmtATH fx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHPA.HPI Instance.AI_SA).
  Proof.
    intros v fp w regs m checksum heap.
    apply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.loopTH_Z fx rc v fp w regs m checksum).
    intros p m' bound frame. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ_of. exact (heap p m' bound frame).
  Qed.

  Local Ltac runtime :=
    first [exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcCall.entryc | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfcLoop.dispatch_okc
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zi.A_infwMsgA.msgv_okA | exact Runtime.gzv_frel_SA | exact Runtime.gzv_fake_flag_SA
          | exact Layout.shadow | exact Layout.blocks | exact Layout.heap_blocks | exact Layout.geometry
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinFW.auwA_enterW_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwFromWinF.auwA_from_win_ok
          | solve [rewrite Instance.AI_SA_E; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.stack_malloc_occ6a_0]
          | solve [intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aNcF.adler32_run6aF_nc_ok fx)]
          | solve [intros fx; exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aProofF.crc32_run6aF_ok fx)] ].

  Theorem sync reservations : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwSStmt.inflate_S_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStop.inflate_S_ok; runtime. Qed.

  Theorem ordinary reservations : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwRStmt.inflate_R_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwRtop.inflate_R_ok; first [exact loop | runtime]. Qed.
  Lemma header_loop (fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState) :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflHdLoopATH.hloop_stmtATH fx
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHPA.HPI Instance.AI_SA).
  Proof.
    intros v fp w regs m buffers header checksum heap.
    apply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflatePushHeaderModesA.header_loop fx rc
      v fp w regs m buffers header checksum).
    intros p m' bound frame. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ_of.
    exact (heap p m' bound frame).
  Qed.

  Theorem header_sync reservations :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHSStmt.inflate_HS_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHStop.inflate_HS_ok; runtime. Qed.

  Theorem header_ordinary reservations :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHRStmt.inflate_HR_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHRtop.inflate_HR_ok;
         first [exact header_loop | runtime]. Qed.
  Theorem window reservations :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwWStmt.inflate_W_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwWtop.inflate_W_ok;
         first [exact loop | exact Layout.tables | runtime]. Qed.

  Theorem header_window reservations :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHWStmt.inflate_HW_stmtA Instance.AI_SA reservations.
  Proof. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHWtop.inflate_HW_ok;
         first [exact header_loop | exact Layout.tables | runtime]. Qed.

  Theorem inflate reservations :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.inflate_stmtA Instance.AI_SA reservations.
  Proof.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwTop.inflate_okA.
    - exact (ordinary reservations).
    - exact (sync reservations).
    - exact (window reservations).
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwHtop.inflate_H_okA.
      + exact (header_ordinary reservations).
      + exact (header_sync reservations).
      + exact (header_window reservations).
  Qed.
End PersistentStream.
