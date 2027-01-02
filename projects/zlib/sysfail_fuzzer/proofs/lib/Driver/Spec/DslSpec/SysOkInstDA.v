(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRun GzWriteRun GzPutRun GzPrintfRun GzReadRun GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA DinvLiftA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA SysWfKeepD SysOkD SysOkDA SysOkKeep59A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkOpsDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRun39 GzRdDinvS GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkSysSA SysOkGzIA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunPf GzWritePf GzWriteRunPf GzPutRunPf GzPrintfRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPf GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadGzreadCS GzRdDinvRunS GzGetsRunOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

 
Lemma sysok_absentA : forall S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok S.
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok_absent. Qed.

Section RunsA.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).

   
  Theorem KSW27_atA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA
      (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
      (@op_mutateS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
         ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa
         ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
         ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
         ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).
  Proof. exact ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsDA.KSOK_27A RESV ). Qed.

  Hypothesis R_setparams : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRun.gzsetparams_run_stmt.
  Hypothesis R_read : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdRun39.gzread_run_stmt.
  Hypothesis R_fread : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzfread_run_stmt.
  Hypothesis R_getc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzgetc_run_stmt.
  Hypothesis R_ungetc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvS.gzungetc_run_stmt.
  Hypothesis R_gets : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsDinv43S.gzgets_run_stmt.
  Hypothesis R_write : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gzwrite_run_stmt.
  Hypothesis R_fwrite : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRun.gzfwrite_run_stmt.
  Hypothesis R_putc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRun.gzputc_run_stmt.
  Hypothesis R_puts : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRun.gzputs_run_stmt.
  Hypothesis R_printf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRun.gzprintf_run_stmt.
  Hypothesis R_comp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_comp_run_L_stmt.
  Hypothesis R_zero : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.gz_zero_run_fine_stmt.
  Hypothesis R_look : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRun.gz_look_runB_stmt.
  Hypothesis R_close : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt.

   
  Theorem KSW_atA : forall sc k, (k < 59)%N -> k <> 27%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA
      (fun d => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
      (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc k).
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc k Hk H27.
    destruct (N.leb_spec k 26) as [L|L].
    - exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsDA.KSOK_loA RESV ) sc k L).
    - destruct (N.leb_spec k 34) as [L2|L2].
      + exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysSA.KSOK_sys_instA RESV ) sc k ltac:(lia)).
      + exact (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzIA.keeps_sysok_35_58A RESV ) R_setparams R_read R_fread
                 R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero R_look R_close sc k ltac:(lia)).
  Qed.

   
  Theorem SKEEP_atA : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z) k, (k < 59)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkDA.keeps_sysokA
      (fun d : DSA => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d
                       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d
                       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d)
                      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV )
            (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
            ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
            ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
            ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd) k).
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc zser_def zser_inf zser_gz zser_fd k Hk d s Hd.
    assert (H : dT (fun x => x = d)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
                     (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV )
                        (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
                        ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
                        ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
                        ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd) k)
                  (fun _ x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t x)))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA, zlib_targetS, zlib_targetS_e.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
      unfold z_stepS.
      destruct (N.eqb_spec k 27) as [->|N27]; [intros x s' ->; exact (KSW27_atA d s' Hd)|].
      destruct (N.leb_spec 28 k) as [H28|H28].
      - eapply dT_bind with (R := fun t x => t = d_t d /\ x = d);
          [unfold tget; apply dT_pure; intros x ->; split; reflexivity|].
        intros t. apply dT_at. intros x [Et ->]. subst t. cbv zeta.
        destruct (SysState.FILE_MAX <? SysState.sysm_file_size (zt_sys (d_t d))).
        + unfold znote, DslPrimD.ret.
          eapply dT_bind with (R := fun _ y => zt_sys (d_t y) = zt_sys (d_t d)).
          * eapply dT_conseq;
              [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysWfKeepD.KHS_note _ _ _ _ (d_h d) (zt_sys (d_t d)))
              | intros y ->; split; reflexivity
              | intros a y [_ E]; exact E].
          * intros a. apply dT_ret. intros y Ey. rewrite Ey. exact (proj2 Hd).
        + intros y s' ->. exact (KSW_atA sc k Hk N27 d s' Hd).
      - intros y s' ->. exact (KSW_atA sc k Hk N27 d s' Hd). }
    exact (H d s eq_refl).
  Qed.

   
  Theorem sysok_keepA_atA : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z) k, (k < 59)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_keepA RESV
      (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd k.
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc zser_def zser_inf zser_gz zser_fd k Hk.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_keepA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA.
    exact (SKEEP_atA sc zser_def zser_inf zser_gz zser_fd k Hk).
  Qed.

   
  Theorem sysok_keep59A_atA : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_keep59A RESV
      (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd.
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc zser_def zser_inf zser_gz zser_fd k Hk.
    exact (sysok_keepA_atA sc zser_def zser_inf zser_gz zser_fd k Hk).
  Qed.
End RunsA.

 
Section InstA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Theorem sysok_keepA_inst : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z) k, (k < 59)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_keepA RESV
      (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd k.
  Proof.
    exact (sysok_keepA_atA RESV
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzSetparamsRunPf.gzsetparams_run
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_bufs)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzReadGzreadCS.gzread_run
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzfread_run
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzgetc_run
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzRdDinvRunS.gzungetc_run
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzGetsRunOI.gzgets_run_of_OI
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gzwrite_run
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRunPf.gzfwrite_run
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gz_write_run_pb
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.gz_write_lfr)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRunPf.gzputc_run
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine_pb
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gz_write_run_pb
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.gz_write_lfr)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPutRunPf.gzputs_run
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gz_write_run_pb
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRunPf.gz_write_lfr)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.gzprintf_run
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_comp_run_L
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.gz_zero_run_fine
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.gz_look_runB
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf).
  Qed.

   
  Theorem sysok_keep59A_inst : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_keep59A RESV
      (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV ) sc)
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV )
      ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) zser_def zser_inf zser_gz zser_fd.
  Proof.
    intros sc zser_def zser_inf zser_gz zser_fd k Hk.
    exact (sysok_keepA_inst sc zser_def zser_inf zser_gz zser_fd k Hk).
  Qed.
End InstA.
