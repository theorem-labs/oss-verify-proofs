(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require ReleaseDeflatePlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require ReleaseInflatePlain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcRep0P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdInitZcClosedP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP ZiStmtHk0P ZiInitZcP ZiInflZcPfPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckU ZcU2StuckOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zc Require ZcU2FactsUS ZcU2DtRunUS ZcU2DtOkUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcStmtDP ZcHkStmtP ZcHkStmtIP ZcC2MainP ZcU2MainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zc Require ZcU2CarInitP ZcU2TotLoopP ZcU2SrepWrP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require LinkPlain.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require DecodePlain.

Section ZcLibDP.
  Context {rc : runConstT}.
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Theorem zc_libDP_of : ZcStmtDP.zc_libDP.
  Proof using DEF.
    pose proof (@ReleaseDeflatePlain.finish rc) as DEND.
    pose proof (@ReleaseInflatePlain.finish rc) as INFEND.
    pose proof (ZdInitZcClosedP.init2_zc_closed rc) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof ZcU2DtOkUS.u2_dt_ok as U2DT.
    pose proof (@ZiInitZcP.init__zcP_ok rc) as INFINIT.
    pose proof (@ZiInflZcPfPE.dinf0_zcPE rc) as DINF.
    assert (C : ZcStmtDP.compress_stmtP) by
      (eapply ZcC2MainP.compress_proof; first [ exact DEF | exact DINIT | exact DEND ]).
    assert (C2 : ZcStmtDP.compress2_stmtP) by
      (eapply ZcC2MainP.compress2_proof; first [ exact DEF | exact DINIT | exact DEND ]).
    pose proof (LinkPlain.linked C C2) as compression.
    let solve_inflate := first [ exact DINF | exact STUCK | exact ZcU2FactsUS.car_inflate_u2 | exact ZcU2FactsUS.ui_inflate_u2
              | exact ZcU2TotLoopP.tot_inflate_p | exact ZcU2CarInitP.car_init2_p | exact ZcU2FactsUS.ui_init2_u2
              | exact ZcU2SrepWrP.srep_wr_p | exact INFINIT | exact INFEND | exact U2DT ] in
    assert (U : ZcStmtDP.uncompress_stmtP) by
      (eapply ZcU2MainP.uncompress_proof; solve_inflate);
    assert (U2 : ZcStmtDP.uncompress2_stmtP) by
      (eapply ZcU2MainP.uncompress2_proof; solve_inflate).
    pose proof (DecodePlain.linked U U2) as decompression.
    constructor.
    - exact (LinkPlain.compress2 compression).
    - exact (DecodePlain.uncompress2 decompression).
    - exact (LinkPlain.compress compression).
    - exact (DecodePlain.uncompress decompression).
  Qed.
End ZcLibDP.
