(*              (Part D, ZD2_P,           ): the top's ZD2_P with every field bound, the P twin of                  
   ZdLib3DP.zd_lib3DP_of at ZdDeflUnionP.dfacts_union3P (DFACTS),        's ZdSetDictP at ADLER_SD (SETDICT) and
   unit-d's ZdCopyClosedP.copy_closedP (COPY). Named premises left: RDI's facts (MI0, BSLIBV0, MIG, BYX, ADLER_SD) and
   the DEQ_PBL_SMALL rows on P (PBLS0, PBLSG). P's deflateParams has no BS_ROOM premise. NEW.
   r17 (          , the RDI text): RDI's five facts are PROVED and bound here (ZdRdiProjP: mi0_P, mig_P, byx_P,
   adler_P; ZdRdiBsP: bslibv0_P). Named premises left: PBLS0, PBLSG and the RDI rows RDIS / RDI_PSW.
   DC14-P (                  , the plain twin of             's "DC14 set";             's              ): zlib 1.4's
   ZdCopyClosedP.copy_closedP takes three rows for the model's copy DeflPend.dcpy14 (DEQ_DC14_row, RDI_DC14_row,
   PH_DEQ_row: image free, U's word for word); zd_lib*DP_ok take them as three named premises. The reset /
   resetkeep / prime rows are the 1.4 ones (deq_*14_okP below, the P twins of ZdRows14U.deq_*14_ok), and
   zd_lib*DP_of is written field by field: a failing `exact` of a 1.3.1 row against ZdLiftP's 1.4 row unfolds
   both model functions (            's finding on U). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLib3DP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflUnionP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdCopyClosedP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiProjP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiBsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdStmtU.   (*        's           RDI_SETDICT, statement only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP ZdRdiProjP.   (* r17g: gsn_stmtP, byx_P *)
Local Open Scope Z_scope.

Section Lib3DPok.
Context {rc : runConstT}.
Hypothesis PBLS0 : ZdDeflUnionP.pbl_small0_stmtP.
Hypothesis PBLSG : ZdDeflUnionP.pbl_smallG_stmtP.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PP : ZdParamsP.gsn_stmtP.   (* r17g: the guard's fact (       's ZdParams rider) *)
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.   (*        's           ZdSetDictU / P's post keeps RDI *)
Hypothesis DEQ_DC14 : ZdCopyClosedP.DEQ_DC14_row.   (* DC14-P: copy_closedP's three rows (zlib 1.4) *)
Hypothesis RDI_DC14 : ZdCopyClosedP.RDI_DC14_row.
Hypothesis PH_DEQ : ZdCopyClosedP.PH_DEQ_row.

Theorem zd_lib3DP_ok : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
Proof.
  eapply ZdLib3DP.zd_lib3DP_of;
    first [ exact (ZdDeflUnionP.dfacts_union3P ZdRdiProjP.mi0_P ZdRdiBsP.bslibv0_P ZdRdiProjP.mig_P ZdRdiProjP.byx_P
                     PBLS0 PBLSG)
          | exact (ZdSetDictP.deflateSetDictionary_stmtP_ok ZdRdiProjP.adler_P RDI_SD)
          | exact (ZdCopyClosedP.copy_closedP rc DEQ_DC14 RDI_DC14 PH_DEQ)
          | exact RDIS | exact RDI_PSW | exact GSN_PP | exact ZdRdiProjP.byx_P ].
Qed.
End Lib3DPok.
