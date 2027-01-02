(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateArms InflateInv InflateInvC InfcLoop InfcCall
  InflatePad InfcWb0 InfcFastOk InfcArms5 InflateIeq.
Import -(notations) InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InfcClPinvU InfcLlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU HookRawU HookRawUProof ZiInflCompHU ZiReset2UProof ZiGetHeaderU ZiCopyL2U ZiInitU ZiSetdictUProof.

                                                              
Lemma cb_c_ok : InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Proof.
  intros NI NO WN TOT0 NI32 NO32 w PI Hm Hh. pose proof (InfcArms5.CB NI NO WN TOT0 NI32 NO32 w PI Hm Hh) as X.
  destruct (InflateArms.codelens_body w) as [c w'|w'|rc w']; [exact X| | exact X].
  destruct X as (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))).
Qed.

Section ZiLib2U.
  Context {rc : runConstT}.

  Theorem zi_lib2DU_of :
    RMalloc_iface.rmalloc_stmt -> RMalloc_iface.rfree_stmt -> ZiStmt2DU.inflateSync_stmtU ZiRepU.srep_inf ->
    ZiStmt2DU.zi_lib2DU ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
  Proof.
    intros MALLOC FREE SY. constructor.
    - exact (ZiInflCompHU.zi_inflate_u InfcFfOk.ffokc InfcFastOk.fastok InfcClPinvU.cl_pinvc cb_c_ok InfcLlU.ll1_stepc
               InfcLlU.ll2c InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc InfcCall.postc
               InfcWb0.askwb (HookRawUProof.zalloc_hook_granted_ok MALLOC) HookRawUProof.zalloc_hook_denied_ok).
    - exact (ZiReset2UProof.zi_reset2_ok FREE).
    - exact (ZiSetdictUProof.zi_setdict9_ok MALLOC (fun fx => @CkLibDU.ck_libDU_proof fx) InflateIeq.SEQ_dict_check).
    - exact ZiGetHeaderU.getheader_U.
    - exact SY.
    - exact (ZiCopyL2U.zi_copy_U_ok MALLOC FREE).
    - exact (ZiInitU.init__U_ok MALLOC).
    - exact (ZiReset2UProof.zi_resetH_ok FREE).                                                      
  Qed.
End ZiLib2U.
