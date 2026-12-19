(** * MgU.MgH.MgInfl12U — inflate's twelve model statements at minigzip's UBSan image MU (       , 2026-11-04; TL
      08:06Z item 2)

           's MgU/MgH/MgU6Inst names them as premises FFOKc .. ASKWB (pc-inflate's IInflSpecU boundary list). They are
    statements about the inflate MODEL (spec/zmodel's pinvc, the arms, the loop, the call), so the image-free proofs
    gzio's U side lays serve as they are (      's census ZI2_U, 10-31; DU/Zi/ZiInflZcU passes the same twelve):
    - FFOKc   J6S/InfcFfOk.ffokc;              FASTOKc  spec/zmodel/InfcFastOk.fastok;
    - CLPINVc J6UM/InfcClPinvU.cl_pinvc;       CBC      DU/Zi/ZiLib2U's cb_c_ok, restated here (InfcArms5.CB with
                                                        the ALeave case's extra WCL conjunct dropped);
    - LL1C / LL2C J6UM/InfcLlU.ll1_stepc / ll2c;
    - DISPATCH spec/zmodel/InfcLoop.dispatch_okc;  ENTRYC InfcCall.entryc;  PADC InflatePad.inf_loop_pad;
    - RCC InfcLoop.inf_loop_rcc;  POSTC InfcCall.postc;  ASKWB InfcWb0.askwb.
    J6UM/InfcClPinvU and J6UM/InfcLlU are        env68's J6U files with their Requires moved to the MU copies of the
    statement files (J6UM/Callee6i, J6UM/InflA_ClS). NEW. Every proof ends in Qed. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateState InflateArms InflateInv InflateInvC InfcLoop InfcCall
  InflatePad InfcWb0 InfcFastOk InfcArms5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM Require InflA_LenF InflA_Cl3 InflA_ClS InfcClPinvU InfcLlU Infl6C.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require InfcFfOk.

Lemma mu_ffokc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.ffok_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S.InfcFfOk.ffokc. Qed.

Lemma mu_fastokc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_LenF.fastok_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcFastOk.fastok. Qed.

Lemma mu_clpinvc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens7.cl_pinv_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InfcClPinvU.cl_pinvc. Qed.

Lemma mu_cbc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_Cl3.InflA_Codelens10.cb_c_stmt.
Proof.
  intros NI NO WN TOT0 NI32 NO32 w PI Hm Hh.
  pose proof (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcArms5.CB NI NO WN TOT0 NI32 NO32 w PI Hm Hh) as X.
  destruct (OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflateArms.codelens_body w) as [c w'|w'|rc w'];
    [exact X| | exact X].
  destruct X as (A1 & A2 & A3 & A4 & A5 & A6 & _). exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 A6))))).
Qed.

Lemma mu_ll1c : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll1_stepc_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InfcLlU.ll1_stepc. Qed.

Lemma mu_ll2c : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InflA_ClS.InflA_LenlensS.ll2c_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.InfcLlU.ll2c. Qed.

Lemma mu_dispatch : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflInvC.dispatch_okc_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcLoop.dispatch_okc. Qed.

Lemma mu_entryc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.entryc_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcCall.entryc. Qed.

Lemma mu_padc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6UM.Infl6C.padc14_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InflatePad.inf_loop_padc. Qed.

Lemma mu_rcc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.rcc_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcLoop.inf_loop_rcc. Qed.

Lemma mu_postc : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflCallC.postc_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcCall.postc. Qed.

Lemma mu_askwb : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6U.InflWb0.askwb_stmt.
Proof. exact OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel.InfcWb0.askwb. Qed.
