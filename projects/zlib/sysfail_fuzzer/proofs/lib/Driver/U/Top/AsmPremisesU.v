(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNIP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS ZSerErrnoS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require AmKillGzXU_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_kindsSU ser_def_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU ZdLibDU ZdSrepZsU Zd2ClosedU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepLawsU LibRepNoWin13.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_inf_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiLawsU ZiLibU ZiMarkUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_siteSU_proof ser_fd_siteSU_proof F_tramp_sysm_fd_info.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
Open Scope Z_scope.

Lemma asm_eni : forall e0 e0' bitmap config payload (s : PState),
  ErrnoNI.teq
    (DslZlibDS.runD_zlibSP_e ZS KD KI KG SD SI SG SF e0 bitmap config payload s)
    (DslZlibDS.runD_zlibSP_e ZS KD KI KG SD SI SG SF e0' bitmap config payload s).
Proof.
  exact (ErrnoNIP.runD_zlibS_errno_ni SCU SD SI SG SF
    ZSerErrnoS.zser_defS_errno ZSerErrnoS.zser_infS_errno
    ZSerErrnoS.ser_gzS_errno ZSerErrnoS.ser_fdS_errno).
Qed.

Lemma asm_gzok : forall m L p g,
  GzStateP.gz_handle_inv DUSImg.psegsUS DR IR RH WH m L p g ->
  List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
Proof. exact AmKillGzXU_lib.GZ_HINV_CLOSEOK_CU. Qed.

Lemma asm_ser_def {rc : runConstT} : @ser_kindsSU.ser_def_stmtSU rc SD LIBU HPU.
Proof.
  eapply ser_def_siteSU_proof.ser_def_siteSU_gen;
    first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLawsU.srep_def_frame_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_frame_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZtRepLawsU.trep_fp_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdSrepZsU.srep_def_zs_okU
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LibRepNoWin13.srep_def_rdi_U
          | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdLibDU.zd_libDU_ok _)
          | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.Zd2ClosedU.zd2_closedU rc)
          | exact asm_frame_s
          | exact asm_vm ].
Qed.

Lemma asm_ser_inf {rc : runConstT} : @ser_kindsSU.ser_inf_stmtSU rc SI LIBU HPU.
Proof.
  eapply ser_inf_siteSU_proof.ser_inf_siteSU_gen;
    first [ exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_frame_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLawsU.srep_inf_zs_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiLibU.zi_libDU_ok
          | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiMarkUE.mark_U_e
          | exact asm_frame_s ].
Qed.

Lemma asm_ser_gz {rc : runConstT} : @ser_kindsSU.ser_gz_stmtSU rc SG LIBU HPU.
Proof.
  eapply ser_gz_siteSU_proof.ser_gz_siteSU_gen;
    first [ exact asm_frame_s
          | exact asm_vm
          | exact asm_kinds
          | exact GzqLeafPfU.gzeof_stmtSU_proof
          | exact GzqLeafPfU.gztell_stmtSU_proof
          | exact GzqLeafPfU.gzerror_stmtSU_proof ].
Qed.

Lemma asm_ser_fd {rc : runConstT} : @ser_kindsSU.ser_fd_stmtSU rc SF LIBU HPU.
Proof.
  eapply ser_fd_siteSU_proof.ser_fd_siteSU_gen;
    first [ exact asm_frame_s
          | exact asm_vm
          | exact F_tramp_sysm_fd_info.tramp_sysm_fd_infoSU_spec ].
Qed.
