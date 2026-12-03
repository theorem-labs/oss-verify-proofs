(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzReadM GzReadFuel StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS GzReadArmS GzRdArmsS GzGetsArmS
     GzWriteArmS GzPutArmsS ArmsGz4951S ArmsGzqS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Open Scope Z_scope.

#[local] Abbreviation ZMDP := (DslMonad.MD PState bptr zt zobj Z).

Section ZArmsGenS.
   
  Variable op_gz_printf : ZMDP.
   
  Variable sc_io_addr : Z.
   
  #[local] Abbreviation gz_look_m := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
  #[local] Abbreviation gz_decomp_m := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).

  Definition z_stepS_allP (op : N) : ZMDP :=
    if (op <=? 26)%N then ZArmsGen.z_stepD_allP op
    else match op with
    | 28%N => @SysArmsS.op_sys_plan PState bptr ps_so set_so_ps
    | 29%N => @SysArmsS.op_file_set PState bptr ps_so set_so_ps
    | 30%N => @SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps
    | 31%N => @SysArmsS.op_file_unlink PState bptr ps_so set_so_ps
    | 32%N => @SysArmsS.op_sys_stat PState bptr ps_so set_so_ps
    | 33%N => @SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps
    | 34%N => @SysArmsS.op_fd_close PState bptr ps_so set_so_ps
    | 35%N => @GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps
    | 36%N => @GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps
    | 37%N => @GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps
    | 38%N => @GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
    | 39%N => @GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps
    | 40%N => @GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 41%N => @GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 42%N => @GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
                gz_look_m gz_decomp_m
    | 43%N => @GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps
    | 44%N => @GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr
    | 45%N => @GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr
    | 46%N => @GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps
    | 47%N => @GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps
    | 48%N => op_gz_printf
    | 49%N => @ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps
    | 50%N => @ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps
    | 51%N => @ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps
    | 52%N => @ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps
    | 53%N => @ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps
    | 54%N => @ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps
    | 55%N => @ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps
    | 56%N => @ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps
    | 57%N => @ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps
    | 58%N => @GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps
    | _ => (DslMonad.retD DSL_SKIP : ZMDP)
    end.

   
  Lemma z_stepS_allP_35 : z_stepS_allP 35 = @GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. reflexivity. Qed.
  Lemma z_stepS_allP_58 : z_stepS_allP 58 = @GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps.
  Proof. reflexivity. Qed.
  Lemma z_stepS_allP_lo : forall op, (op <= 26)%N -> z_stepS_allP op = ZArmsGen.z_stepD_allP op.
  Proof. intros op H. unfold z_stepS_allP. apply N.leb_le in H. rewrite H. reflexivity. Qed.
End ZArmsGenS.
