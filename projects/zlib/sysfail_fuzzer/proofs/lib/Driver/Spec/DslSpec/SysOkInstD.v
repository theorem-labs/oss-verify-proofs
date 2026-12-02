(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRun GzWriteRun GzPutRun GzPrintfRun GzReadRun GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsGenS48 SysWfKeepD SysOkD GzModeTie GzTieD LibInvD OIdef DinvWQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkOpsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdRun39 GzRdDinvS GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkSysS GzTiePlugS SysOkGzI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
Lemma libinvD_weaken : forall (OI OI' : zobj -> Prop) (d : DS), (forall o, OI' o -> OI o) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OI' d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OI d.
Proof.
  intros OI OI' d H (P & F & B & N). refine (conj P (conj _ (conj B N))).
  eapply Forall_impl; [|exact F]. intros e He o Ho Hl. exact (H o (He o Ho Hl)).
Qed.

 
Lemma libinvS_D : forall d : DS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.libinvD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D d.
Proof.
  intros d L. eapply libinvD_weaken; [| exact L].
  intros o H. first [exact H| exact (proj1 H)| exact (proj1 (proj1 H))].
Qed.



Theorem PS_OF_at : forall d : DS, dinv d -> arm_room d ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS d ->
  SysState.sys_wf (zt_sys (d_t d)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d.
Proof.
  intros d D R L W. pose proof (libinvS_D d L) as LD.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE_intro.
  - exact (proj1 LD).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.okg_of_libinv d D LD).
  - exact W.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvWQ.WQG_libinvD
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (fun o H => H) d LD).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvWQ.UIG_libinvD
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (fun o H => H) d LD).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvWQ.WBG_libinvD
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (fun o H => H) d LD).
Qed.

 
 
 
 
Theorem KSW27_at :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
    (fun d => (dinv d /\ arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG).
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.KSOK_27. Qed.

 
Theorem KSWK_def_at : forall i z ds,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS d
              /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds))
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD z ds (hclr i d)).
Proof.
  intros i z ds.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok_mono;
    [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.KSOK_K_def i z ds)|].
  intros d (S & D & L & H). exact (conj S (conj D (conj (libinvS_D d L) H))).
Qed.

Theorem KSWK_inf_at : forall i z st,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS d
              /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st))
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI z st (hclr i d)).
Proof.
  intros i z st.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok_mono;
    [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.KSOK_K_inf i z st)|].
  intros d (S & D & L & H). exact (conj S (conj D (conj (libinvS_D d L) H))).
Qed.

Theorem KSWK_gz_at : forall i g,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)) /\ dinv d
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.libinvS d
              /\ h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g))
    (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG g (hclr i d)).
Proof.
  intros i g.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok_mono;
    [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.KSOK_K_gz i g)|].
  intros d (S & D & L & H). exact (conj S (conj D (conj (libinvS_D d L) H))).
Qed.

 
Theorem KTIE_at : forall sc k, (k < 59)%N -> k <> 27%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzTieD.keeps_tie
    (fun d => (dinv d /\ arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d))
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzTiePlugS.KTIE_inst. Qed.

 
Theorem KTIE27_at :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzTieD.keeps_tie
    (fun d => (dinv d /\ arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d)
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d))
    (@op_mutateS PState bptr raw_malloc ps_so set_so_ps OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG).
Proof. exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzTiePlugS.KTIE27_inst. Qed.

 
 
 
Section Runs.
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

   
  Theorem KSW_at : forall sc k, (k < 59)%N -> k <> 27%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
      (fun d => (dinv d /\ arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d)
                /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc k).
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc k Hk H27.
    destruct (N.leb_spec k 26) as [L|L].
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsD.KSOK_lo sc k L).
    - destruct (N.leb_spec k 34) as [L2|L2].
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkSysS.KSOK_sys_inst sc k ltac:(lia)).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.SysOkGzI.keeps_sysok_35_58 R_setparams R_read R_fread
                 R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero R_look R_close sc k ltac:(lia)).
  Qed.

   
  Theorem SKEEP_at : forall sc
      (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
      (zser_gz : zt -> Z -> GzStateS.gzst -> list Z) (zser_fd : zt -> Z -> list Z) k, (k < 59)%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.keeps_sysok
      (fun d : DS => (dinv d /\ arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLift.DPRE d)
                     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t d)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         (zlib_targetSP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc)
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG zser_def zser_inf zser_gz zser_fd) k).
  Proof using R_setparams R_read R_fread R_getc R_ungetc R_gets R_write R_fwrite R_putc R_puts R_printf R_comp R_zero
              R_look R_close.
    intros sc zser_def zser_inf zser_gz zser_fd k Hk d s Hd.
    assert (H : dT (fun x => x = d)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
                     (zlib_targetSP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS sc)
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKD
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKI
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZKG zser_def zser_inf zser_gz zser_fd) k)
                  (fun _ x => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok (zt_sys (d_t x)))).
    { unfold zlib_targetSP, zlib_targetS, zlib_targetS_e. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
      unfold z_stepS.
      destruct (N.eqb_spec k 27) as [->|N27]; [intros x s' ->; exact (KSW27_at d s' Hd)|].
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
        + intros y s' ->. exact (KSW_at sc k Hk N27 d s' Hd).
      - intros y s' ->. exact (KSW_at sc k Hk N27 d s' Hd). }
    exact (H d s eq_refl).
  Qed.
End Runs.
