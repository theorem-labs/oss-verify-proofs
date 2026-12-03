(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqRun SysAbsentOk GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD SysWfKillD GzEaGzOpsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzOpenArmS GzCfgArmsS GzCloseArmS ArmsGzqS SysOkGzA SysOkGzAA
  SysOkGzKitA SysOkGzB SysOkGzBA SysOkGzI SysWfSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk FileLeaves FileCalls GzipFiles GzipPositionLogic.
Local Open Scope Z_scope.
Section Files.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (sc : Z).
  #[local] Abbreviation dm := (amallocD resv).
  #[local] Abbreviation term := (DriverWalk.arm resv sc).
  #[local] Abbreviation keep_file := (FileLeaves.keeps_file resv sc).
  Local Ltac private H := eapply GzipFiles.keep; [apply KW_of_KHS, H|].
  Local Ltac finish_new := eapply dT_bind; [apply GzipFiles.install|intros; apply dT_ret; auto].
  Local Ltac model law absence arg mode := eapply GzipFiles.keep;
    [apply SysWfKillD.KW_zliftS; intros gh y gh' _ [W A] E;
      exact (conj (law ZHooksD.G0 arg mode gh y gh' W E) (absence arg mode gh y gh' A E))|].
  Lemma open_file : keep_file 35%N.
  Proof. apply GzipFiles.leaf. change (term 35%N) with (@GzOpenArmS.op_gz_open PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzOpenArmS.op_gz_open. private (@KHS_cstr PStateA aptr). intros [p|]; [|GzipFiles.skip].
    private (@GzEaGzOpsD.KHS_gz_modeD PStateA aptr). intros [mode rw]. model SysOkGzA.gzopen_m_wfk SysOkGzI.K35_AOK (firstn (DeflateApi2.zstrlen p) p) mode.
    intros [g|]; private (@KHS_tget PStateA aptr); intros t; GzipFiles.note; [finish_new|GzipFiles.skip].
  Qed.
  Lemma open_fd : keep_file 36%N.
  Proof. apply GzipFiles.leaf. change (term 36%N) with (@GzCfgArmsS.op_gz_dopen PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzCfgArmsS.op_gz_dopen. private (@KHS_choice PStateA aptr). intros src.
    eapply GzipFiles.keep. { apply KW_of_KHS. intros h S. cbv zeta. repeat first [apply KHSa_of, KHS_choice|apply KHSa_of, KHS_hget|khs_step]. }
    intros [fd|]; [|GzipFiles.skip]. private (@GzEaGzOpsD.KHS_gz_modeD PStateA aptr). intros [mode rw].
    model SysOkGzA.gzdopen_m_wfk SysOkGzI.K36_AOK fd mode. intros [g|]; GzipFiles.note; [finish_new|GzipFiles.skip].
  Qed.
  Lemma buffers : keep_file 37%N. Proof. apply FileCalls.fixed, SysOkGzAA.TK_37A. Qed.
  Lemma offset : keep_file 53%N.
  Proof. apply GzipFiles.leaf. change (term 53%N) with (@ArmsGzqS.op_gz_offset PStateA aptr dm afreeD psa_so set_so_psa).
    unfold ArmsGzqS.op_gz_offset. eapply dT_bind; [apply GzipFiles.handle|intros h]. apply GzipPositionLogic.dT_pre_constR. intros _.
    destruct h as [[[i n] g]|]; [|GzipFiles.skip]. eapply GzipFiles.keep.
    - destruct (GzqS.gz_valid g); [|apply KW_ret]. eapply GzipFiles.runL; [apply (SysOkGzB.offset_lift_runW _ g nil)|apply SysOkGzI.K53_AOK].
    - intros r. GzipFiles.note. GzipFiles.skip.
  Qed.
  Lemma clearerr : keep_file 56%N.
  Proof. apply GzipFiles.leaf. change (term 56%N) with (@ArmsGzqS.op_gz_clearerr PStateA aptr dm afreeD psa_so set_so_psa).
    unfold ArmsGzqS.op_gz_clearerr. eapply dT_bind; [apply GzipFiles.handle|intros h]. apply GzipPositionLogic.dT_pre_constR. intros H.
    destruct h as [[[i n] g]|]; [|GzipFiles.skip]. destruct (H i n g eq_refl) as (_ & _ & _ & HA).
    eapply GzipFiles.keep; [eapply GzipFiles.runL; [apply GzqRun.gzclearerr_run; [exact HA|apply Permutation_refl]|apply SysOkGzI.K56_AOK]|intros g1].
    eapply dT_conseq; [apply GzipFiles.fixed|intros d [W _]; exact W|auto].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore, znote, DslPrimD.modify.
    apply SysWfSysSA.TK_bindA; [apply SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity|intros].
    apply SysWfSysSA.TK_bindA; [apply SysWfSysSA.TK_noteA|intros; apply SysWfSysSA.TK_retA].
  Qed.
  Lemma close : keep_file 58%N.
  Proof. apply GzipFiles.leaf. change (term 58%N) with (@GzCloseArmS.op_gz_close PStateA aptr dm afreeD psa_so set_so_psa).
    unfold GzCloseArmS.op_gz_close. eapply dT_bind; [apply GzipFiles.hget|intros w]. apply GzipPositionLogic.dT_pre_constR. intros H.
    private (@KHS_choice PStateA aptr). intros v. destruct w as [[i e]|]; [|GzipFiles.skip].
    destruct (h_p e) as [o|] eqn:E; [destruct o as [?|?|? ?|? ?|g|?]|]; try solve [GzipFiles.skip].
    pose proof (H i e g eq_refl E) as O. eapply dT_bind with (R:=fun _ => GzipFiles.file).
    - apply dT_at. intros d [W _]. eapply SysOkGzBA.gzc_call_sokAA; [exact SysOkGzI.KGZ_AOK|exact O|exact W].
    - intros r. apply GzipFiles.fixed. unfold znote, DslPrimD.modify.
      apply SysWfSysSA.TK_bindA; [destruct (GzCloseArmS.gzc_closes v (h_n e)); [apply SysWfSysSA.TK_modifyA; intros d; destruct d; reflexivity|apply SysWfSysSA.TK_retA]|intros].
      apply SysWfSysSA.TK_bindA; [apply SysWfSysSA.TK_tgetA|intros]. apply SysWfSysSA.TK_bindA; [apply SysWfSysSA.TK_noteA|intros; apply SysWfSysSA.TK_retA].
  Qed.
End Files.
