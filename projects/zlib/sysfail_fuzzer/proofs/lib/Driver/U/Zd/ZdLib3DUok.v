(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib3DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflUnionU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdSetDictU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdCopyClosedU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiProjU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiSdStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsU ZdRdiProjU.    
Local Open Scope Z_scope.

Section Lib3DUok.
Context {rc : runConstT}.
Hypothesis PBLS0 : ZdDeflUnionU.pbl_small0_stmtU.
Hypothesis PBLSG : ZdDeflUnionU.pbl_smallG_stmtU.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.    
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.    
Hypothesis DEQ_DC14 : ZdCopyClosedU.DEQ_DC14_row.    
Hypothesis RDI_DC14 : ZdCopyClosedU.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedU.PH_DEQ_row.

Theorem zd_lib3DU_ok : @ZdStmt2DU.zd_lib2DU rc ZdRepU.srep_def ZtRepU.trep.
Proof.
  eapply ZdLib3DU.zd_lib3DU_of;
    first [ exact (ZdDeflUnionU.dfacts_union3 ZdRdiProjU.mi0_U ZdRdiBsU.bslibv0_U ZdRdiProjU.mig_U ZdRdiProjU.byx_U
                     PBLS0 PBLSG)
          | exact ZdRdiBsU.bsroom_U
          | exact (ZdSetDictU.deflateSetDictionary_stmtU_ok ZdRdiBsU.bsroom_U ZdRdiProjU.adler_U RDI_SD)
          | exact (ZdCopyClosedU.copy_closed rc DEQ_DC14 RDI_DC14 PH_DEQ)
          | exact RDIS | exact RDI_PSW | exact GSN_PU | exact ZdRdiProjU.byx_U ].
Qed.
End Lib3DUok.
