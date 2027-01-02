(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require ReleaseDeflateUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateEnd Require ReleaseInflateUbsan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitZcClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiZcClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZcStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcC2MainUE ZcU2MainUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2CarInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2TotU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2SrepWrU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2DtOkU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require LinkUbsan.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require DecodeUbsan.

Section ZcLibDUE.
  Context {rc : runConstT}.
  Hypothesis DEF : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).

  Theorem zc_libDUE_of : ZcStmtDUE.zc_libDUE.
  Proof.
    pose proof (@ReleaseDeflateUbsan.finish rc) as DEND.
    pose proof (@ReleaseInflateUbsan.finish rc) as INFEND.
    pose proof (@RF_mallocE.rmalloc_spec_e rc) as MALLOC.
    pose proof (ZdInitZcClosedUE.init2_zc_closed_e rc MALLOC) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof (@ZiZcClosedUE.init__zc_closed_e rc MALLOC) as INFINIT.
    pose proof (@ZiZcClosedUE.dinf0_zc_closed_e rc MALLOC) as DINF.
    assert (C : ZcStmtDUE.compress_stmtU_e) by
      (eapply ZcC2MainUE.compress_e_proof; first [ exact DEF | exact DINIT | exact DEND ]).
    assert (C2 : ZcStmtDUE.compress2_stmtU_e) by
      (eapply ZcC2MainUE.compress2_e_proof; first [ exact DEF | exact DINIT | exact DEND ]).
    pose proof (LinkUbsan.linked C C2) as compression.
    let solve_inflate := first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2CarInitU.car_init2_u | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrU.srep_wr_u | exact INFINIT | exact INFEND | exact ZcU2DtOkU.u2_dt_ok ] in
    assert (U : ZcStmtDUE.uncompress_stmtU_e) by
      (eapply ZcU2MainUE.uncompress_e_proof; solve_inflate);
    assert (U2 : ZcStmtDUE.uncompress2_stmtU_e) by
      (eapply ZcU2MainUE.uncompress2_e_proof; solve_inflate).
    pose proof (DecodeUbsan.linked U U2) as decompression.
    constructor.
    - exact (LinkUbsan.compress2 compression).
    - exact (DecodeUbsan.uncompress2 decompression).
    - exact (LinkUbsan.compress compression).
    - exact (DecodeUbsan.uncompress decompression).
  Qed.
End ZcLibDUE.
