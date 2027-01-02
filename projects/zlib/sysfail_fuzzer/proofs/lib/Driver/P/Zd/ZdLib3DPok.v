(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require StoreDictionaryPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require LibraryPlain.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.   From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLib3DP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdDeflUnionP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdCopyClosedP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRdiProjP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRdiBsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiSdStmtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdParamsP ZdRdiProjP.    
Local Open Scope Z_scope.

Section Lib3DPok.
Context {rc : runConstT}.
Hypothesis PBLS0 : ZdDeflUnionP.pbl_small0_stmtP.
Hypothesis PBLSG : ZdDeflUnionP.pbl_smallG_stmtP.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.    
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.    
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.    
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib3DP_ok : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply ZdLib3DP.zd_lib3DP_of;
    first [ exact (ZdDeflUnionP.dfacts_union3P ZdRdiProjP.mi0_P ZdRdiBsP.bslibv0_P ZdRdiProjP.mig_P ZdRdiProjP.byx_P
                     PBLS0 PBLSG)
          | exact (StoreDictionaryPlain.lower ZdRdiProjP.adler_P RDI_SD)
          | exact (@LibraryPlain.copy rc DEQ_DC14 RDI_DC14 PH_DEQ)
          | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
Qed.
End Lib3DPok.
