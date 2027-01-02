(*              (Part D, ZD2_U,           ): the top's ZD2_U with every field bound: ZdLib3DU.zd_lib3DU_of at
   ZdDeflUnionU.dfacts_union3 (DFACTS),        's ZdSetDictU at BS_ROOM_SD / ADLER_SD (SETDICT) and unit-d's
   ZdCopyClosedU.copy_closed (COPY). Named premises left: RDI's facts of a represented state (MI0, BSLIBV0, MIG, BYX,
   BS_ROOM_SD, ADLER_SD) and the DEQ_PBL_SMALL rows (PBLS0, PBLSG). NEW.
   r17 (          , the RDI text): RDI's six facts are PROVED and bound here (ZdRdiProjU: mi0_U, mig_U, byx_U,
   adler_U; ZdRdiBsU: bslibv0_U, bsroom_U). Named premises left: the DEQ_PBL_SMALL rows (PBLS0, PBLSG) and the RDI
   rows of the posts (RDIS) and of deflateParams' switch (RDI_PSW), whose owners discharge them.
   DC14 (                       , the "DC14 set";             's              ): zlib 1.4's ZdCopyClosedU.copy_closed
   takes three rows for the model's copy DeflPend.dcpy14 (DEQ_DC14_row, RDI_DC14_row, PH_DEQ_row: the first two carry
   DeflPend.PH as a named premise, the third is the flip's row); zd_lib3DU_ok takes them as three named premises. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLib3DU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflUnionU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdSetDictU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdCopyClosedU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRdiProjU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRdiBsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiSdStmtU.   (*        's           RDI_SETDICT, statement only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdParamsU ZdRdiProjU.   (* r17g: gsn_stmtU, byx_U *)
Local Open Scope Z_scope.

Section Lib3DUok.
Context {rc : runConstT}.
Hypothesis PBLS0 : ZdDeflUnionU.pbl_small0_stmtU.
Hypothesis PBLSG : ZdDeflUnionU.pbl_smallG_stmtU.
Hypothesis RDIS : ZdRdiStmtU.rdi_apisU.
Hypothesis RDI_PSW : ZdHzPswU.RDI_PARAMS_SWITCH14.
Hypothesis GSN_PU : ZdParamsU.gsn_stmtU.   (* r17g: the guard's fact (       's ZdParams rider) *)
Hypothesis RDI_SD : ZdRdiSdStmtU.RDI_SETDICT.   (*        's           ZdSetDictU / P's post keeps RDI *)
Hypothesis DEQ_DC14 : ZdCopyClosedU.DEQ_DC14_row.   (* DC14: copy_closed's three rows (zlib 1.4) *)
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
