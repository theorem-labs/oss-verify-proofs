(* unit-d (C0,           close-out staffing;        's census row C0): the plain compress2 / uncompress2 record
   ZcStmtDU.zc_libDU (the top's ZC_U) from the two laid Section theorems ZcC2MainU.compress2_proof and
   ZcU2MainU.uncompress2_proof, with every Section hypothesis that has a laid proof bound to it: CARI / UIINF / UIINIT
   (ZcU2FactsU), CARINIT (ZcU2CarInitU), TOTI (ZcU2TotU), SRWR (ZcU2SrepWrU), DEND (ZdEndHkU) and INFEND (ZiEndHkU),
   the last two at DU/RF_free_spec's rfree, DINIT (C2,        's ZdInitZcClosedU), STUCK (C4, pc-inflate's
   ZcU2StuckOk), INFINIT (C5, ZiInitZcU at DU/RF_malloc_spec's rmalloc), U2DT (C5's fix (B), ZcU2DtOkU) and DINF (C3,
         's ZiInflZcU.dinf0_zc at DU/RF_malloc_spec's rmalloc; SHORT gone since       ). The one without a proof yet
   stays a hypothesis of this Section: DEF (C1). mmap-port's               (C0p) is the P twin. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcRep0U.   (* srep_def_zc0, DEF's stream (C1 rider) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdEndHkU ZdInitZcClosedU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiStmtHkU ZiStmtHk0U ZiEndHkU ZiInitZcU ZiInflZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZcStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcHkStmtU ZcHkStmtIU ZcC2MainU ZcU2MainU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2CarInitU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2TotU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2SrepWrU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcU2DtOkU.

Section ZcLibDU.
  Context {rc : runConstT}.
  (* C1 rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0) *)
  Hypothesis DEF : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).

  Theorem zc_libDU_of : ZcStmtDU.zc_libDU.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof as RFREE.
    pose proof (ZdEndHkU.deflateEnd_zc_ok RFREE) as DEND.
    pose proof (ZiEndHkU.inflateEnd_zc_ok RFREE) as INFEND.
    pose proof (ZdInitZcClosedU.init2_zc_closed rc) as DINIT.
    pose proof ZcU2StuckOk.inf_stuck as STUCK.
    pose proof (ZiInitZcU.init__zc_ok OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec) as INFINIT.
    (*                     (       C3): DINF is the hp = 0 instance; uncompress2's stream never gets a gz_header *)
    pose proof (@ZiInflZcU.dinf0_zc rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec) as DINF.
    constructor.
    - eapply ZcC2MainU.compress2_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - eapply ZcU2MainU.uncompress2_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2CarInitU.car_init2_u | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrU.srep_wr_u | exact INFINIT | exact INFEND | exact ZcU2DtOkU.u2_dt_ok ].
    - (* zlib 1.4 (      ,           ): compress's own wrapper *)
      eapply ZcC2MainU.compress_proof; first [ exact DEF | exact DINIT | exact DEND ].
    - (* zlib 1.4 (      ,           ): uncompress's own wrapper over uncompress2_z *)
      eapply ZcU2MainU.uncompress_proof;
        first [ exact DINF | exact STUCK | exact ZcU2FactsU.car_inflate_u2 | exact ZcU2FactsU.ui_inflate_u2
              | exact ZcU2TotU.tot_inflate_u2 | exact ZcU2CarInitU.car_init2_u | exact ZcU2FactsU.ui_init2_u2
              | exact ZcU2SrepWrU.srep_wr_u | exact INFINIT | exact INFEND | exact ZcU2DtOkU.u2_dt_ok ].
  Qed.
End ZcLibDU.
