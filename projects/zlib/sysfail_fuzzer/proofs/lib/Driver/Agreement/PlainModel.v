(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf GzPrintfRunPf GzCompRunPf GzReadRunPf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadCS GzRdDinvRunS GzGetsRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsFactsS44_58 InstFactsS SysOkInstD Run27InstD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD ZArmsInstRS ArmsGzRP48 ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP PlainHaltsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require ScratchAddress.

Module PlainEquiv := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.EquivD.
Module PlainTop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZTopDsl.

Definition keeps_syscalls :=
  SysOkInstD.KSW_at AssembleP.asm_r_setparams
    GzReadGzreadCS.gzread_run GzRdDinvRunS.gzfread_run
    GzRdDinvRunS.gzgetc_run GzRdDinvRunS.gzungetc_run GzGetsRunOI.gzgets_run_of_OI
    GzWritePf.gzwrite_run ZArmsFactsS44_58.put_fwrite_run ZArmsFactsS44_58.put_putc_run
    ZArmsFactsS44_58.put_puts_run GzPrintfRunPf.gzprintf_run GzCompRunPf.gz_comp_run_L
    GzCompRunPf.gz_zero_run_fine GzReadRunPf.gz_look_runB GzCloseRunNoWfPf.gzclose_run_nowf_pf.

 
Definition plain_tree_equiv :=
  PlainEquiv.equivD_gen ZS KD KI KG SD SI SG SF ZArmsModelS.libinvS AssembleP.asm_am_P
    (ZArmsInstRS.AR_instS ArmsGzRP48.armP_48 SCP)
    (keeps_syscalls SCP) SysOkInstD.KSW27_at SysOkInstD.PS_OF_at
    SysOkInstD.KSWK_def_at SysOkInstD.KSWK_inf_at SysOkInstD.KSWK_gz_at
    (SysOkInstD.KTIE_at SCP) SysOkInstD.KTIE27_at Run27InstD.KRUN27_at InstFactsS.LIBINV_OKH_S.

Definition plain_impl :=
  AssembleP.plain_impl_P PlainHaltsP.arms_closed_P PlainHaltsP.arm27_closed_P PlainHaltsP.kill_closed_P.

Definition ubsan_agreement_from_impl
    (U : PlainTop.ubsanD_impl_stmt (ZArmsModelS.ZSTEPS AddrUS.d_sc_io) KD KI KG SD SI SG SF) :=
  PlainEquiv.zc_dsl_ubsan_M ZS KD KI KG SD SI SG SF ZArmsModelS.libinvS AssembleP.asm_am_P
    (ZArmsInstRS.AR_instS ArmsGzRP48.armP_48 SCP) InstFactsS.LIBINV_OKH_S
    (keeps_syscalls SCP) SysOkInstD.KSW27_at SysOkInstD.PS_OF_at
    SysOkInstD.KSWK_def_at SysOkInstD.KSWK_inf_at SysOkInstD.KSWK_gz_at
    (SysOkInstD.KTIE_at SCP) SysOkInstD.KTIE27_at Run27InstD.KRUN27_at
    plain_impl ltac:(rewrite (ScratchAddress.plain_steps_sc SCP AddrUS.d_sc_io); exact U).
