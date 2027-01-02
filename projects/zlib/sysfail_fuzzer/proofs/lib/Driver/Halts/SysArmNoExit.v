(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzReadM GzReadFuel StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS GzOpenArmS GzCfgArmsS GzReadArmS GzRdArmsS GzGetsArmS
  GzWriteArmS GzPutArmsS ArmsGz4951S ArmsGzqS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv SpineNoExit ArmNoExit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Hint Resolve nx_raw_malloc nx_raw_free nx_zliftD nx_zliftZC nx_zliftS nx_stageD nx_keepD nx_want_def nx_want_inf
  nx_note_msg nx_report_ihdr nx_hd_put_sync nx_dsl_cstr nx_KILL nx_dsl_hput_K nx_dsl_hdrop_K nx_replayD : nx.
Ltac nxI := nxD; try apply nx_raw_malloc; try apply nx_raw_free.

 
Lemma nx_keep_capD : forall a b c, noexitD (ZArmsD.keep_capD raw_malloc raw_free a b c).
Proof. intros. unfold ZArmsD.keep_capD. cbv zeta. nxI. Qed.
Lemma nx_gz_extrasD : forall n, noexitD (@ZArmsD.gz_extrasD PState bptr n).
Proof. induction n as [|n IH]; cbn [ZArmsD.gz_extrasD]; cbv zeta; nxI; try exact IH. Qed.
Hint Resolve nx_gz_extrasD : nx.
Lemma nx_gz_modeD : noexitD (@ZArmsD.gz_modeD PState bptr).
Proof. unfold ZArmsD.gz_modeD. cbv zeta. nxI. Qed.
Lemma nx_gzq_handle : noexitD (@ArmsGzqS.gzq_handle PState bptr).
Proof. unfold ArmsGzqS.gzq_handle. cbv zeta. nxI. Qed.
Lemma nx_gzc_call : forall a g, noexitD (GzCloseArmS.gzc_call raw_malloc raw_free a g).
Proof. intros. unfold GzCloseArmS.gzc_call. cbv zeta. nxI. Qed.
Hint Resolve nx_keep_capD nx_gz_modeD nx_gzq_handle nx_gzc_call : nx.

 

Lemma nx_op28 : forall sc : Z, noexitD (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_sys_plan. cbv zeta. nxI. Qed.

Lemma nx_op29 : forall sc : Z, noexitD (@SysArmsS.op_file_set PState bptr ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_file_set. cbv zeta. nxI. Qed.

Lemma nx_op30 : forall sc : Z, noexitD (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_file_get. cbv zeta. nxI. Qed.

Lemma nx_op31 : forall sc : Z, noexitD (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_file_unlink. cbv zeta. nxI. Qed.

Lemma nx_op32 : forall sc : Z, noexitD (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_sys_stat. cbv zeta. nxI. Qed.

Lemma nx_op33 : forall sc : Z, noexitD (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_fd_open. cbv zeta. nxI. Qed.

Lemma nx_op34 : forall sc : Z, noexitD (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps).
Proof. intros sc. unfold SysArmsS.op_fd_close. cbv zeta. nxI. Qed.

Lemma nx_op35 : forall sc : Z, noexitD (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzOpenArmS.op_gz_open. cbv zeta. nxI. Qed.

Lemma nx_op36 : forall sc : Z, noexitD (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzCfgArmsS.op_gz_dopen. cbv zeta. nxI. Qed.

Lemma nx_op37 : forall sc : Z, noexitD (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps).
Proof. intros sc. unfold GzCfgArmsS.op_gz_buffer. cbv zeta. nxI. Qed.

Lemma nx_op38 : forall sc : Z, noexitD (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)).
Proof. intros sc. unfold GzCfgArmsS.op_gz_setparams. cbv zeta. nxI. Qed.

Lemma nx_op39 : forall sc : Z, noexitD (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzReadArmS.op_gz_read. cbv zeta. nxI. Qed.

Lemma nx_op40 : forall sc : Z, noexitD (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
Proof. intros sc. unfold GzRdArmsS.op_gz_fread. cbv zeta. nxI. Qed.

Lemma nx_op41 : forall sc : Z, noexitD (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
Proof. intros sc. unfold GzRdArmsS.op_gz_getc. cbv zeta. nxI. Qed.

Lemma nx_op42 : forall sc : Z, noexitD (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
Proof. intros sc. unfold GzRdArmsS.op_gz_ungetc. cbv zeta. nxI. Qed.

Lemma nx_op43 : forall sc : Z, noexitD (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzGetsArmS.op_gz_gets. cbv zeta. nxI. Qed.

Lemma nx_op44 : forall sc : Z, noexitD (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
Proof. intros sc. unfold GzWriteArmS.op_gz_write. cbv zeta. nxI. Qed.

Lemma nx_op45 : forall sc : Z, noexitD (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
Proof. intros sc. unfold GzPutArmsS.op_gz_fwrite. cbv zeta. nxI. Qed.

Lemma nx_op46 : forall sc : Z, noexitD (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzPutArmsS.op_gz_putc. cbv zeta. nxI. Qed.

Lemma nx_op47 : forall sc : Z, noexitD (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzPutArmsS.op_gz_puts. cbv zeta. nxI. Qed.

Lemma nx_op49 : forall sc : Z, noexitD (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGz4951S.op_gz_flush. cbv zeta. nxI. Qed.

Lemma nx_op50 : forall sc : Z, noexitD (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGz4951S.op_gz_seek. cbv zeta. nxI. Qed.

Lemma nx_op51 : forall sc : Z, noexitD (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGz4951S.op_gz_rewind. cbv zeta. nxI. Qed.

Lemma nx_op52 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_tell. cbv zeta. nxI. Qed.

Lemma nx_op53 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_offset. cbv zeta. nxI. Qed.

Lemma nx_op54 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_eof. cbv zeta. nxI. Qed.

Lemma nx_op55 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_direct. cbv zeta. nxI. Qed.

Lemma nx_op56 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_clearerr. cbv zeta. nxI. Qed.

Lemma nx_op57 : forall sc : Z, noexitD (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
Proof. intros sc. unfold ArmsGzqS.op_gz_error. cbv zeta. nxI. Qed.

Lemma nx_op58 : forall sc : Z, noexitD (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. intros sc. unfold GzCloseArmS.op_gz_close. cbv zeta. nxI. Qed.

Hint Resolve nx_op28 nx_op29 nx_op30 nx_op31 nx_op32 nx_op33 nx_op34 nx_op35 nx_op36 nx_op37 nx_op38 nx_op39 nx_op40 nx_op41 nx_op42 nx_op43 nx_op44 nx_op45 nx_op46 nx_op47 nx_op49 nx_op50 nx_op51 nx_op52 nx_op53 nx_op54 nx_op55 nx_op56 nx_op57 nx_op58 : nx.

 
Theorem nx_z_stepS_allP : forall p48 sc, noexitD p48 -> forall op, noexitD (ZArmsGenS.z_stepS_allP p48 sc op).
Proof.
  intros p48 sc H48 op. unfold ZArmsGenS.z_stepS_allP.
  destruct (op <=? 26)%N; [apply nx_z_stepD_allP|].
  repeat (lazymatch goal with |- noexitD (match ?x with _ => _ end) => destruct x end; cbv beta iota).
  all: first [ lazymatch goal with
    | |- noexitD (@SysArmsS.op_sys_plan PState bptr ps_so set_so_ps) => exact (nx_op28 sc)
    | |- noexitD (@SysArmsS.op_file_set PState bptr ps_so set_so_ps) => exact (nx_op29 sc)
    | |- noexitD (@SysArmsS.op_file_get PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op30 sc)
    | |- noexitD (@SysArmsS.op_file_unlink PState bptr ps_so set_so_ps) => exact (nx_op31 sc)
    | |- noexitD (@SysArmsS.op_sys_stat PState bptr ps_so set_so_ps) => exact (nx_op32 sc)
    | |- noexitD (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op33 sc)
    | |- noexitD (@SysArmsS.op_fd_close PState bptr ps_so set_so_ps) => exact (nx_op34 sc)
    | |- noexitD (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op35 sc)
    | |- noexitD (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op36 sc)
    | |- noexitD (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps) => exact (nx_op37 sc)
    | |- noexitD (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)) => exact (nx_op38 sc)
    | |- noexitD (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op39 sc)
    | |- noexitD (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)) => exact (nx_op40 sc)
    | |- noexitD (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)) => exact (nx_op41 sc)
    | |- noexitD (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G) (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)) => exact (nx_op42 sc)
    | |- noexitD (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op43 sc)
    | |- noexitD (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) _) => exact (nx_op44 sc)
    | |- noexitD (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) _) => exact (nx_op45 sc)
    | |- noexitD (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op46 sc)
    | |- noexitD (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op47 sc)
    | |- noexitD (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op49 sc)
    | |- noexitD (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op50 sc)
    | |- noexitD (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op51 sc)
    | |- noexitD (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps) => exact (nx_op52 sc)
    | |- noexitD (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op53 sc)
    | |- noexitD (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps) => exact (nx_op54 sc)
    | |- noexitD (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op55 sc)
    | |- noexitD (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op56 sc)
    | |- noexitD (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps) => exact (nx_op57 sc)
    | |- noexitD (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps) => exact (nx_op58 sc)
    | |- noexitD (DslMonad.retD _) => apply noexitD_ret
    end | exact H48 ].
Qed.



Theorem ARM_NOEXIT_inst : forall p48 sc, noexitD p48 ->
  ARM_NOEXIT_lawS (ZArmsGenS.z_stepS_allP p48 sc) (ZArmsD.zkillD_def raw_malloc raw_free)
    (ZArmsD.zkillD_inf raw_malloc raw_free) (ZArmsD.zkillD_gz raw_malloc raw_free).
Proof.
  intros p48 sc H48. split; [exact (nx_z_stepS_allP p48 sc H48)|].
  split; [intros; apply nx_zkillD_def; [exact nx_raw_malloc| exact nx_raw_free]|].
  split; [intros; apply nx_zkillD_inf; [exact nx_raw_malloc| exact nx_raw_free]|].
  intros; apply nx_zkillD_gz; [exact nx_raw_malloc| exact nx_raw_free].
Qed.

 
Theorem ARM_NOEXIT_instP : forall p48 sc, noexitD p48 ->
  ARM_NOEXIT_lawS (ZArmsGenS.z_stepS_allP p48 sc) ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP.
Proof. exact ARM_NOEXIT_inst. Qed.
