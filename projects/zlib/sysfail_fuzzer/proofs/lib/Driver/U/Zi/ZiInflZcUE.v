(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateArms InflateInv InflateInvC InfcLoop InfcCall
  InflatePad InfcWb0 InfcFastOk InfcArms5 InflateIeq InflateCarrier.
Import -(notations) InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InfcClPinvU InfcLlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require InfcFfOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGU ZiLib2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookGUE HookGUEProof ZiInflHkUE.

Section ZiInflZcUE.
  Context {rc : runConstT}.

                                                                                                                         
                                                                            
  Theorem dinf0_zcE :
    ZcHookUE.zc_zalloc_granted_e -> ZcHookUE.zc_zalloc_denied_e ->
    ZiInflHkUE.infl_stmt_at (hi := ZiStmtHkU.HI_ZC) (fun _ => Z_to_bv 64 12) 0.
  Proof.
    intros G D.
    exact (ZiInflHkUE.infl_stmt_at0 (hi := ZiStmtHkU.HI_ZC) (fun _ => Z_to_bv 64 12)
             InfcFfOk.ffokc InfcFastOk.fastok InfcClPinvU.cl_pinvc ZiLib2U.cb_c_ok InfcLlU.ll1_stepc InfcLlU.ll2c
             InfcLoop.dispatch_okc InfcCall.entryc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.padc_proof InfcLoop.inf_loop_rcc InfcCall.postc InfcWb0.askwb
             (HookGUEProof.zalloc_hook_granted_gE_zc G)
             (HookGUEProof.zalloc_hook_denied_gE_zc D)
             (fun s C => InflateCarrier.car_lxs s C)).
  Qed.
End ZiInflZcUE.
