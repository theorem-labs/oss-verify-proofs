(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require deflatePending_siteO_r2_proofSU deflateBound_siteO_r2_proofSU
  SrepHaxU deflateTune_siteOSU_proof deflateGetDictionary_siteO_r2_proofSU deflateSetDictionary_siteOSU_proof
  deflateReset_siteOSU_proof deflatePrime_siteOSU_proof LibRepThemesSU_proof LibRepDefUnusedSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LibRepNoWin13 ZtTfpSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsZsU Zd2ClosedU ZdLibDU ZdLawsAdlerU ZdRdiSymLoU ZdLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU003 ClosedArmsU001 ClosedArmsU27 AsmGzCloseU
  AsmArmsU_05 AsmArmsU_06 AsmArmsU_07 AsmArmsU_09 AsmArmsU_11 AsmArmsU_13.

Lemma dmono_U : forall m L HA HA' pv z ds, SDEF m L HA pv z ds ->
  (forall a h, HA a = Some h -> HA' a = Some h) -> SDEF m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds H M.
  exact ((proj1 SrepHaxU.SREP_HAX_T_inst) m L HA HA' pv z ds H (fun a h _ E => M a h E)).
Qed.

Ltac low_rep rc := first [repkit | exact dmono_U | exact (@Zd2ClosedU.zd2_closedU rc) | exact (ZdLibDU.zd_libDU_ok rc)
  | exact ZdLawsZsU.srep_def_zsh_ok | exact ZdLawsAdlerU.srep_def_adler_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.LibRepNoWin13.srep_def_rdi_U
  | exact ZdRdiSymLoU.blk_setdict14 | exact ZdRdiSymLoU.blk_prime14 | exact ZdLiftU.deflatePrime_stmtU_r11
  | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_some_ok | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_hp_nz_ok | exact asm_blks | exact asm_frame | exact asm_vm
  | solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_slot_def_ok; repkit]
  | solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_ztinv_ok; repkit] | solve [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lr_zstrm_ok; repkit] ].

Section Sites.
Context {rc : runConstT}.

Lemma pend_U : @AsmArmsU_11.P_11_PEND_SU rc.
Proof. eapply deflatePending_siteO_r2_proofSU.deflatePending_siteO_r2_proofSU; low_rep rc. Qed.
Lemma bound_U : @AsmArmsU_11.P_11_BOUND_SU rc.
Proof. eapply deflateBound_siteO_r2_proofSU.deflateBound_siteO_r2_proofSU; low_rep rc. Qed.
Definition closed_arm_11_U := @AsmArmsU_11.arm_11_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_def_U pend_U bound_U.

Lemma tune_U : @AsmArmsU_05.P_05_DTUNE rc.
Proof. eapply deflateTune_siteOSU_proof.deflateTune_siteOSU_proof; exact (@Zd2ClosedU.zd2_closedU rc). Qed.
Definition closed_arm_05_U := @AsmArmsU_05.arm_05_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_def_U tune_U.

Lemma dict_U : @AsmArmsU_06.P_06_DSD rc.
Proof. eapply deflateSetDictionary_siteOSU_proof.dsd_body with (srep_def := SDEF) (trep := TREP); low_rep rc. Qed.
Definition closed_arm_06_U := @AsmArmsU_06.arm_06_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_def_U dict_U.

Lemma getdict_U : @AsmArmsU_07.P_07_DGD rc.
Proof. eapply deflateGetDictionary_siteO_r2_proofSU.deflateGetDictionary_siteO_r2_proofSU; low_rep rc. Qed.
Definition closed_arm_07_U := @AsmArmsU_07.arm_07_U rc AsmGzCloseU.kill_U ClosedArmsU003.want_def_U
  getdict_U ClosedArmsU001.keep_U ClosedArmsU27.keep_file_U.
End Sites.
