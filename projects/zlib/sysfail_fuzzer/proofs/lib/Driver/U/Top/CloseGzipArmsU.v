(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDirect Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRewind Require RewindUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipSeek Require PositionUbsan.
From Stdlib Require Import ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require KeepGzMiscS Keep4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_noteGOU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU_proof hgetN_siteSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDirectKeepProofU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmArmsU_50 AsmArmsU_51 BindGzDirectU AsmArmsU_58 AsmGzCloseU ClosedArmsU40Read.

Section Operations.
Context {rc : runConstT}.

Definition arm_50_U := @AsmArmsU_50.arm_50_U rc
  A_noteGOU.note_siteGSU_proof hgetN_siteSU_proof.hgetN_siteSU_proof
  (Keep4951S.bud_keep_50S SCU SD SI SG SF) (Keep4951S.blk_keep_50S SCU SD SI SG SF)
  (@PositionUbsan.lower rc).

Definition arm_51_U := @AsmArmsU_51.arm_51_U rc
  (Keep4951S.bud_keep_51S SCU SD SI SG SF) (Keep4951S.blk_keep_51S SCU SD SI SG SF)
  hget0_siteSU_proof.hget0_siteSU_proof A_noteGOU.note_siteGSU_proof
  (@RewindUbsan.lower rc).

Definition direct_contract : GzipDirect.Spec.contract GzipDirect.Ubsan.image :=
  GzipDirect.Ubsan.lift (GzDirectKeepProofU.gzdirect_stmtSUK_proof ClosedArmsU40Read.look_U).

Definition arm_55_U := @BindGzDirectU.arm_55_U rc
  (KeepGzMiscS.bud_keep_gz55S SCU SD SI SG SF)
  (KeepGzMiscS.blk_keep_gz55S SCU SD SI SG SF)
  (GzipDirect.Ubsan.lower direct_contract).

Definition arm_58_U := @AsmArmsU_58.arm_58_U rc AsmGzCloseU.gzclose_U
  AsmGzCloseU.gzclose_read_U AsmGzCloseU.gzclose_write_U
  F_tramp_sysm_get.tramp_sysm_nfdsSU_spec A_noteGOU.note_siteGSU_proof hget0_siteSU_proof.hget0_siteSU_proof.
End Operations.
