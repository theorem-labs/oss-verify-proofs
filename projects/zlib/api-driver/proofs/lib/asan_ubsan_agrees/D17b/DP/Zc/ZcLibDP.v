(* mmap-port (C0p,           close-out staffing;        's census row C0p): the plain compress / uncompress record
   ZcStmtDP.zc_libDP (the top's ZC_P) from the three laid Section theorems ZcC2MainP.compress2_proof,
   ZcU2MainP.uncompress2_proof and ZcCMainP.compress_proof, with every Section hypothesis that has a laid proof bound to
   it: CARI / UIINF / UIINIT (ZcU2FactsU, P uses the U statements), CARINIT (ZcU2CarInitP), TOTI (ZcU2TotLoopP), SRWR
   (ZcU2SrepWrP), DEND (ZdEndHkP) and INFEND (ZiEndHkP), the last two at DP/RF_free_spec's rfree, DINIT (C2p,
   mmap-port's ZdInitZcClosedP), STUCK (C4, pc-inflate's ZcU2StuckOk), INFINIT (C5p, DP/Zi/ZiInitZcP at
   DP/RF_malloc_spec's rmalloc), U2DT (C5's fix (B), unit-d's ZcU2DtOkU, shared with U) and DINF (C3p, the hp = 0
   form:        's ZiInflZcP.dinf0_zcP, no premise since        ). The one without a proof yet stays a hypothesis of
   this Section: DEF (C1p). unit-d's               (C0) is the U twin. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcRep0P.   (* srep_def_zc0P, DEF's stream (C1p rider) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdEndHkP ZdInitZcClosedP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.                              
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiStmtHkP ZiStmtHk0P ZiEndHkP ZiInitZcP ZiInflZcP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtRunU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtOkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcStmtDP ZcHkStmtP ZcHkStmtIP ZcC2MainP ZcU2MainP.   (* zlib 1.4: no ZcCMainP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcU2CarInitP ZcU2TotLoopP ZcU2SrepWrP.

Section ZcLibDP.
  Context {rc : runConstT}.
  (* C1p rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0P) *)
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Theorem zc_libDP_of : ZcStmtDP.zc_libDP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof as RFREE.
    pose proof (ZdEndHkP.deflateEnd_zcP_ok RFREE) as DEND.
    pose proof (ZiEndHkP.inflateEnd_zcP_ok RFREE) as INFEND.
    pose proof (ZdInitZcClosedP.init2_zc_closed rc) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof ZcU2DtOkU.u2_dt_ok as U2DT.
    pose proof (ZiInitZcP.init__zcP_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec) as INFINIT.
    pose proof (@ZiInflZcP.dinf0_zcP rc) as DINF.   (* C3p: the hp = 0 instance (                   ) *)
    constructor.
    - eapply ZcC2MainP.compress2_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainP.uncompress2_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotLoopP.tot_inflate_p | exact ZcU2CarInitP.car_init2_p | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrP.srep_wr_p | exact INFINIT | exact INFEND | exact U2DT ].
    - (* zlib 1.4 (      ,           ): compress is a wrapper over compress2_z on the plain image too; its 1.3.1 own
         body (ZcCLoopP / ZcCTopP / ZcCMainP) is gone from the image *)
      eapply ZcC2MainP.compress_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - (* zlib 1.4 (      ,           ): uncompress's own wrapper over uncompress2_z *)
      eapply ZcU2MainP.uncompress_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotLoopP.tot_inflate_p | exact ZcU2CarInitP.car_init2_p | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrP.srep_wr_p | exact INFINIT | exact INFEND | exact U2DT ].
  Qed.
End ZcLibDP.
