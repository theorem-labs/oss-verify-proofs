(* SPDX-License-Identifier: MIT *)
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ModelOKD.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmModelsAt.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAM0S.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAMS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInstHiS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRun.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRunPf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.

Lemma asm_r_setparams : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRun.gzsetparams_run_stmt.
Proof.
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRunPf.gzsetparams_run
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs).
Qed.



Definition asm_skeep :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.SKEEP_at
    asm_r_setparams
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gzwrite_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_fwrite_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_putc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_puts_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_L
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.gz_look_runB
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf
    SCU SD SI SG SF.

 
Definition asm_dkeep :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInstHiS.dkeep_S
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
    SCU SD SI SG SF.

 
Definition asm_am_U : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.arm_model ZS KD KI KG
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAMS.AM_S
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAM0S.ZDUMMYS SCU
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsAM0S.AM0S
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmModelsAt.asm_armPS_all SCU)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmModelsAt.asm_armLS_all SCU).

 
Definition asm_mok_U : ZTopDsl.model_okD_stmt ZS KD KI KG SD SI SG SF
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.usegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_init_pc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_phdrs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.UREAD_STAGE :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ModelOKD.model_okD_U ZS KD KI KG SD SI SG SF
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS asm_am_U
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW_at
       asm_r_setparams
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gzwrite_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_fwrite_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_putc_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsS44_58.put_puts_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_run
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_L
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.gz_look_runB
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf
       SCU)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSW27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.PS_OF_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_def_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_inf_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KSWK_gz_at
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE_at SCU)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkInstD.KTIE27_at
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.Run27InstD.KRUN27_at.
