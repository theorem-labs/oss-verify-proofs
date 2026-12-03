(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcRep0P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdEndHkP ZdInitZcClosedP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP ZiStmtHk0P ZiEndHkP ZiInitZcP ZiInflZcPfPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU ZcU2StuckOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2FactsUS ZcU2DtRunUS ZcU2DtOkUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcStmtDP ZcHkStmtP ZcHkStmtIP ZcC2MainP ZcU2MainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcU2CarInitP ZcU2TotLoopP ZcU2SrepWrP.

Section ZcLibDP.
  Context {rc : runConstT}.
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Theorem zc_libDP_of : ZcStmtDP.zc_libDP.
  Proof using DEF.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_free_spec.rfree_spec_proof as RFREE.
    pose proof (ZdEndHkP.deflateEnd_zcP_ok RFREE) as DEND.
    pose proof (ZiEndHkP.inflateEnd_zcP_ok RFREE) as INFEND.
    pose proof (ZdInitZcClosedP.init2_zc_closed rc) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof ZcU2DtOkUS.u2_dt_ok as U2DT.
    pose proof (@ZiInitZcP.init__zcP_ok rc) as INFINIT.
    pose proof (@ZiInflZcPfPE.dinf0_zcPE rc) as DINF.
    constructor.
    - eapply ZcC2MainP.compress2_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainP.uncompress2_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsUS.car_inflate_u2 | exact ZcU2FactsUS.ui_inflate_u2
              | exact ZcU2TotLoopP.tot_inflate_p | exact ZcU2CarInitP.car_init2_p | exact ZcU2FactsUS.ui_init2_u2
              | exact ZcU2SrepWrP.srep_wr_p | exact INFINIT | exact INFEND | exact U2DT ].
    - eapply ZcC2MainP.compress_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainP.uncompress_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsUS.car_inflate_u2 | exact ZcU2FactsUS.ui_inflate_u2
              | exact ZcU2TotLoopP.tot_inflate_p | exact ZcU2CarInitP.car_init2_p | exact ZcU2FactsUS.ui_init2_u2
              | exact ZcU2SrepWrP.srep_wr_p | exact INFINIT | exact INFEND | exact U2DT ].
  Qed.
End ZcLibDP.
