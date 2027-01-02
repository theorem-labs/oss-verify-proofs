(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzReadM GzReadFuel StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS GzReadArmS GzRdArmsS GzGetsArmS
     GzWriteArmS GzPutArmsS ArmsGz4951S ArmsGzqS GzCloseArmS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Open Scope Z_scope.

#[local] Abbreviation PSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (DslMonad.MD PSA aptrA zt zobj Z).

Section ZArmsModelSA.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.
  #[local] Abbreviation gsoA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so.
  #[local] Abbreviation ssoA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa.
  #[local] Abbreviation gz_look_m := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
  #[local] Abbreviation gz_decomp_m := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

   
  Definition z_stepSA_all (sc_io_addr : Z) (op : N) : ZMDA :=
    if (op <=? 26)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all dmA dfA gsoA ssoA op
    else match op with
    | 28%N => @SysArmsS.op_sys_plan PSA aptrA gsoA ssoA
    | 29%N => @SysArmsS.op_file_set PSA aptrA gsoA ssoA
    | 30%N => @SysArmsS.op_file_get PSA aptrA dmA dfA gsoA ssoA
    | 31%N => @SysArmsS.op_file_unlink PSA aptrA gsoA ssoA
    | 32%N => @SysArmsS.op_sys_stat PSA aptrA gsoA ssoA
    | 33%N => @SysArmsS.op_fd_open PSA aptrA dmA dfA gsoA ssoA
    | 34%N => @SysArmsS.op_fd_close PSA aptrA gsoA ssoA
    | 35%N => @GzOpenArmS.op_gz_open PSA aptrA dmA dfA gsoA ssoA
    | 36%N => @GzCfgArmsS.op_gz_dopen PSA aptrA dmA dfA gsoA ssoA
    | 37%N => @GzCfgArmsS.op_gz_buffer PSA aptrA gsoA ssoA
    | 38%N => @GzCfgArmsS.op_gz_setparams PSA aptrA dmA dfA gsoA ssoA StrError.strerror_m (@GzErrorS.gz_error_h)
    | 39%N => @GzReadArmS.op_gz_read PSA aptrA dmA dfA gsoA ssoA
    | 40%N => @GzRdArmsS.op_gz_fread PSA aptrA dmA dfA gsoA ssoA StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 41%N => @GzRdArmsS.op_gz_getc PSA aptrA dmA dfA gsoA ssoA StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 42%N => @GzRdArmsS.op_gz_ungetc PSA aptrA dmA dfA gsoA ssoA StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 43%N => @GzGetsArmS.op_gz_gets PSA aptrA dmA dfA gsoA ssoA
    | 44%N => @GzWriteArmS.op_gz_write PSA aptrA dmA dfA gsoA ssoA (@ZArmsD.stageD PSA aptrA) sc_io_addr
    | 45%N => @GzPutArmsS.op_gz_fwrite PSA aptrA dmA dfA gsoA ssoA (@ZArmsD.stageD PSA aptrA) sc_io_addr
    | 46%N => @GzPutArmsS.op_gz_putc PSA aptrA dmA dfA gsoA ssoA
    | 47%N => @GzPutArmsS.op_gz_puts PSA aptrA dmA dfA gsoA ssoA
    | 48%N => @GzPrintfArmS.op_gz_printf PSA aptrA dmA dfA gsoA ssoA
    | 49%N => @ArmsGz4951S.op_gz_flush PSA aptrA dmA dfA gsoA ssoA
    | 50%N => @ArmsGz4951S.op_gz_seek PSA aptrA dmA dfA gsoA ssoA
    | 51%N => @ArmsGz4951S.op_gz_rewind PSA aptrA dmA dfA gsoA ssoA
    | 52%N => @ArmsGzqS.op_gz_tell PSA aptrA gsoA ssoA
    | 53%N => @ArmsGzqS.op_gz_offset PSA aptrA dmA dfA gsoA ssoA
    | 54%N => @ArmsGzqS.op_gz_eof PSA aptrA gsoA ssoA
    | 55%N => @ArmsGzqS.op_gz_direct PSA aptrA dmA dfA gsoA ssoA
    | 56%N => @ArmsGzqS.op_gz_clearerr PSA aptrA dmA dfA gsoA ssoA
    | 57%N => @ArmsGzqS.op_gz_error PSA aptrA gsoA ssoA
    | 58%N => @GzCloseArmS.op_gz_close PSA aptrA dmA dfA gsoA ssoA
    | _ => (DslMonad.retD DSL_SKIP : ZMDA)
    end.

   
  Definition ZSTEPSA (sc : Z) := z_stepSA_all sc.
  Definition ZKDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def dmA dfA.
  Definition ZKIA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf dmA dfA.
  Definition ZKGA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz dmA dfA.
End ZArmsModelSA.
