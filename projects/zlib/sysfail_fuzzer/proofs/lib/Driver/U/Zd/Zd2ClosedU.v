(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdPblSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdDeflSplitRU ZdDeflUnionU ZdLib3DUok ZdParamsU
  ZdCopyClosedU ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdHzPswU ZdRdiSdU ZdDeqCopy14U ZdRdiCopy14U.

 
Theorem pbl_small0_US : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflUnionU.pbl_small0_stmtU.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW _ AD BSL IBV.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSplitRU.dfacts_g0R m L HA pv z ds ds' S p gh gzh inb out_cap
           flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DI_pbl512 ds DI0) AD BSL IBV).
Qed.

Theorem pbl_smallG_US : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflUnionU.pbl_smallG_stmtU.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G1 DG W HW _ AD BY.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflSplitRU.dfacts_gnR m L HA pv z ds ds' S p gh gzh inb out_cap
           flush SR DQ SA BYR IL OC FL HD G1 DG W HW
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdPblSmallU.DIG_pbl512 ds DG) AD BY).
Qed.

Section Zd2ClosedU.
Context {rc : runConstT}.

Theorem zd2_closedU :
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd_lib2DU rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepU.trep.
Proof.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLib3DUok.zd_lib3DU_ok;
    first [ exact pbl_small0_US | exact pbl_smallG_US
          | exact (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiPostTPU.rdi_tune
                    (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiPostU.rdi_sethdr
                      (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiRkU.rdi_resetkeep
                        (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiRkU.rdi_reset
                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiPostTPU.rdi_prime))))
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdHzPswU.rdi_params_switch14
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsU.gsn_okU
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiSdU.rdi_setdict
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip ].
Qed.
End Zd2ClosedU.
