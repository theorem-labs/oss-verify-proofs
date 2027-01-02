(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzErrorS GzReadM GzReadFuel GzRdSFuel GzEAKeep GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS ArmsGz4951S GzCfgArmsS GzOpenArmS GzWriteArmS GzPutArmsS
     GzPrintfArmS GzCloseArmS GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD GzEaOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import EaKeepD GzEaGzOpsD.    
Open Scope Z_scope.

#[local] Abbreviation F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.GZ_RD_FUEL.
#[local] Abbreviation strerr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m.

 
Lemma KEA_P35 : KEA (@GzOpenArmS.op_gz_open PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op35 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzopen_m_EA). Qed.
Lemma KEA_P36 : KEA (@GzCfgArmsS.op_gz_dopen PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op36 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzdopen_m_EA). Qed.
Lemma KEA_P37 : KEA (@GzCfgArmsS.op_gz_buffer PState bptr ps_so set_so_ps).
Proof. exact (KEA_op37 ps_so set_so_ps GzEAKeep.gzbuffer_m_EA_R). Qed.
Lemma KEA_P38 : KEA (@GzCfgArmsS.op_gz_setparams PState bptr raw_malloc raw_free ps_so set_so_ps strerr (@GzErrorS.gz_error_h)).
Proof. exact (KEA_op38 raw_malloc raw_free ps_so set_so_ps strerr (@GzErrorS.gz_error_h) GzEAKeep.gzsetparams_m_eakeep). Qed.

 
Lemma KEA_P39 : KEA (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op39 raw_malloc raw_free ps_so set_so_ps (fun len g => GzEAKeepLoad.gzread_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F len g)). Qed.
Lemma KEA_P40 : KEA (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps strerr (@GzErrorS.gz_error_h)
                      (fun G => @GzReadFuel.rd_look strerr G) (fun G => @GzReadFuel.rd_decomp strerr F G)).
Proof.
  exact (KEA_op40 raw_malloc raw_free ps_so set_so_ps
           (fun size nitems g => GzEAKeepLoad.gzfread_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F size nitems g)).
Qed.
Lemma KEA_P41 : KEA (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps strerr (@GzErrorS.gz_error_h)
                      (fun G => @GzReadFuel.rd_look strerr G) (fun G => @GzReadFuel.rd_decomp strerr F G)).
Proof.
  exact (KEA_op41 raw_malloc raw_free ps_so set_so_ps (fun g => GzEAKeepLoad.gzgetc_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F g)
           (fun g => GzEAKeepLoad.gzgetc_macro_keepR strerr F F (GzRdSFuel.GZ_RD_SFUEL g) F g)).
Qed.
Lemma KEA_P42 : KEA (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps strerr (@GzErrorS.gz_error_h)
                      (fun G => @GzReadFuel.rd_look strerr G) (fun G => @GzReadFuel.rd_decomp strerr F G)).
Proof. exact (KEA_op42 raw_malloc raw_free ps_so set_so_ps (fun c g => GzEAKeepLoad.gzungetc_keepR strerr F (GzRdSFuel.GZ_RD_SFUEL g) F c g)). Qed.
Lemma KEA_P43 : KEA (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op43 raw_malloc raw_free ps_so set_so_ps (fun len g => GzEAKeepLoad.gzgets_keepR strerr F (GzRdSFuel.GZ_RD_SFUEL g) F len g)). Qed.

 
Lemma KEA_P44 : forall sc : Z, KEA (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
Proof.
  intros sc. exact (KEA_op44 raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc
                      (@GzEaOpsD.KHS_stage PState bptr) GzEAKeep.gzwrite_m_eakeep).
Qed.
Lemma KEA_P45 : forall sc : Z, KEA (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
Proof.
  intros sc. exact (KEA_op45 raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc
                      (@GzEaOpsD.KHS_stage PState bptr) GzEAKeep.gzfwrite_m_eakeep).
Qed.
Lemma KEA_P46 : KEA (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op46 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzputc_m_eakeep). Qed.
Lemma KEA_P47 : KEA (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op47 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzputs_m_eakeep). Qed.
Lemma KEA_P48 : KEA (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op48 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzprintf_x_eakeep). Qed.

 
Lemma KEA_P49 : KEA (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op49 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzflush_m_eakeep). Qed.
Lemma KEA_P50 : KEA (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op50 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzseek_m_eakeep). Qed.
Lemma KEA_P51 : KEA (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op51 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzrewind_m_eakeep). Qed.

 
Lemma KEA_P52 : KEA (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
Proof. exact (KEA_op52 ps_so set_so_ps). Qed.
Lemma KEA_P53 : KEA (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op53 raw_malloc raw_free ps_so set_so_ps). Qed.
Lemma KEA_P54 : KEA (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
Proof. exact (KEA_op54 ps_so set_so_ps). Qed.
Lemma KEA_P55 : KEA (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op55 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzdirect_hm_eakeep). Qed.
Lemma KEA_P56 : KEA (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op56 raw_malloc raw_free ps_so set_so_ps GzEAKeep.gzclearerr_hm_eakeep). Qed.
Lemma KEA_P57 : KEA (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
Proof. exact (KEA_op57 ps_so set_so_ps). Qed.
Lemma KEA_P58 : KEA (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof. exact (KEA_op58 raw_malloc raw_free ps_so set_so_ps). Qed.
