(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeepMalloc.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_mallocE.                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndHkUE ZdInitZcClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiEndHkUE ZiZcClosedUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZcStmtDUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcC2MainUE ZcU2MainUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2CarInitU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2TotU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2SrepWrU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcU2DtOkU.

Section ZcLibDUE.
  Context {rc : runConstT}.
  Hypothesis DEF : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).

  Theorem zc_libDUE_of : ZcStmtDUE.zc_libDUE.
  Proof.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof as RFREE.
    pose proof BrkKeepMalloc.brk_keeps_raw_malloc as KM.
    pose proof BrkKeepMalloc.brk_keeps_raw_free as KF.
    pose proof (ZdEndHkUE.deflateEnd_zc_e_ok KM KF RFREE) as DEND.
    pose proof (ZiEndHkUE.inflateEnd_zc_e_ok KM KF RFREE) as INFEND.
    pose proof (@RF_mallocE.rmalloc_spec_e rc) as MALLOC.
    pose proof (ZdInitZcClosedUE.init2_zc_closed_e rc MALLOC) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof (@ZiZcClosedUE.init__zc_closed_e rc MALLOC) as INFINIT.
    pose proof (@ZiZcClosedUE.dinf0_zc_closed_e rc MALLOC) as DINF.
    constructor.
    - eapply ZcC2MainUE.compress2_e_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainUE.uncompress2_e_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2CarInitU.car_init2_u | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrU.srep_wr_u | exact INFINIT | exact INFEND | exact ZcU2DtOkU.u2_dt_ok ].
    - eapply ZcC2MainUE.compress_e_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainUE.uncompress_e_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2CarInitU.car_init2_u | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrU.srep_wr_u | exact INFINIT | exact INFEND | exact ZcU2DtOkU.u2_dt_ok ].
  Qed.
End ZcLibDUE.
