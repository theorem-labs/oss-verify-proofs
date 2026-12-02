(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkD DinvKeepDA DinvKeepSA DinvKeepGzA SysOkOpsDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWfPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts KitFacts.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState DslZlibDS DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokLogicFdsSA MokPrimSA MokTickKitSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkKeep59A.
Import ListNotations.
Open Scope Z_scope.

Section ArmsAllSA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Notation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Notation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Notation LOGOK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK).
  #[local] Notation dspecT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT NMAX).
  #[local] Notation DINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Notation CAPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS.
  #[local] Notation flaws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK).
  #[local] Notation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io).
  #[local] Notation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS).
  #[local] Notation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).
  #[local] Notation KS_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KS_SA.
   
  #[local] Notation SOKPRE d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA d).
  Hypothesis IOR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis HREQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ROOM REQOK.
  Hypothesis HAR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ARENA REQOK.
   
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).

  

  Lemma OB_op27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N) 2.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb Pos.eqb].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.op_mutateS. cbv beta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_flag|]. intros kf.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice|]. intros mode. cbv zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_hget|]. intros g.
    match goal with |- MokTickKitSA.OB (match ?x with _ => _ end) _ => destruct x as [[src sn]|] end;
      [| apply (MokTickKitSA.OB_mono _ 0); [first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]| lia]].
    match goal with |- MokTickKitSA.OB (if ?b then _ else _) _ => destruct b end;
      [apply (MokTickKitSA.OB_mono _ 0); [first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]| lia]|].
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_u16|]. intros o16.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_u16|]. intros l16.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_choice|]. intros mk. cbv zeta.
    apply MokTickKitSA.OB_bind_l; [apply MokTickKitSA.OB_dup|]. intros c.
    destruct c as [copy|];
      [| apply (MokTickKitSA.OB_mono _ 0); [first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]| lia]].
    apply MokTickKitSA.OB_bind_l.
    { cbv beta zeta.
      match goal with |- MokTickKitSA.OB (if ?b then _ else _) _ => destruct b end;
        [first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]|].
      match goal with |- MokTickKitSA.OB (if ?b then _ else _) _ => destruct b end;
        [ cbv zeta; apply MokTickKitSA.OB_bind0;
            [apply MokTickKitSA.OB_fill| intros fb; first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]]
        | first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]]. }
    intros r. destruct r as [copy' lenr]. cbv beta iota zeta.
    apply (MokTickKitSA.OB_bind _ _ 1 1 2); [apply MokTickKitSA.OB_znote| |lia]. intros _.
    apply (MokTickKitSA.OB_bind _ _ 1 0 1); [apply MokTickKitSA.OB_zreport| |lia]. intros _.
    apply MokTickKitSA.OB_bind0; [apply MokTickKitSA.OB_hput| intros _; first [apply MokTickKitSA.OB_ret' | apply MokTickKitSA.OB_ret]].
  Qed.

   
  Theorem MUT_OUTB_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ SOKPRE d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT) 27%N.
  Proof.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
      [exact OB_op27| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia].
  Qed.

  #[local] Notation DS := (dstate aptr ZT ZOBJ).
  #[local] Notation OKHd := (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).
  #[local] Notation KGZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S.
  Ltac mut_kz := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.

   
  Lemma okhd_vstable27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable OKHd.
  Proof.
    intros d d' Hd Hv. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq in Hv.
    destruct Hv as (_ & _ & _ & Eh & _ & _). cbv beta in Hd |- *. rewrite Eh. exact Hd.
  Qed.

  

  Lemma TKP_op27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP OKHd
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N) KGZ.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb Pos.eqb].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.op_mutateS. cbv beta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.VMPt_flag; exact okhd_vstable27| apply MokTickKitSA.TK_flag| intros kf| mut_kz| mut_kz].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.KEEPS_choice| apply MokTickKitSA.TK_choice| intros mode| mut_kz| mut_kz]. cbv zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.VMPt_hget; exact okhd_vstable27| apply MokTickKitSA.TK_hget| intros g| mut_kz| mut_kz].
    match goal with |- MokTickKitSA.TKP _ (match ?x with _ => _ end) _ => destruct x as [[src sn]|] end;
      [| apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0);
           [first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]| mut_kz]].
    match goal with |- MokTickKitSA.TKP _ (if ?b then _ else _) _ => destruct b end;
      [apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0);
         [first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]| mut_kz]|].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.VMPt_u16; exact okhd_vstable27| apply MokTickKitSA.TK_u16| intros o16| mut_kz| mut_kz].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.VMPt_u16; exact okhd_vstable27| apply MokTickKitSA.TK_u16| intros l16| mut_kz| mut_kz].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.KEEPS_choice| apply MokTickKitSA.TK_choice| intros mk| mut_kz| mut_kz]. cbv zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [apply MokTickKitSA.KEEPS_dup| apply MokTickKitSA.TK_dup| intros c| mut_kz| mut_kz].
    destruct c as [copy|];
      [| apply MokTickKitSA.TKP_of_TK; apply (MokTickKitSA.TK_mono _ 0);
           [first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]| mut_kz]].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ); [ | | intros r| mut_kz| mut_kz].
    { cbv beta zeta.
      match goal with |- MokTickKitSA.KEEPS _ (if ?b then _ else _) => destruct b end;
        [apply MokTickKitSA.KEEPS_ret'|].
      match goal with |- MokTickKitSA.KEEPS _ (if ?b then _ else _) => destruct b end;
        [ cbv zeta; apply MokTickKitSA.KEEPS_bind;
            [apply MokTickKitSA.VMPt_fill; exact okhd_vstable27| intros fb; apply MokTickKitSA.KEEPS_ret']
        | apply MokTickKitSA.KEEPS_ret']. }
    { cbv beta zeta.
      match goal with |- MokTickKitSA.TK (if ?b then _ else _) _ => destruct b end;
        [first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]|].
      match goal with |- MokTickKitSA.TK (if ?b then _ else _) _ => destruct b end;
        [ cbv zeta; apply MokTickKitSA.TK_bind0;
            [apply MokTickKitSA.TK_fill| intros fb; first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]]
        | first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]]. }
    destruct r as [copy' lenr]. cbv beta iota zeta.
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; apply MokTickKitSA.VMPt_note; exact okhd_vstable27
      | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; apply MokTickKitSA.TK_note| intros _| mut_kz| mut_kz].
    eapply MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ);
      [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport; apply MokTickKitSA.VMPt_report; exact okhd_vstable27
      | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport; apply MokTickKitSA.TK_report| intros _| mut_kz| mut_kz].
    eapply MokTickKitSA.TKP_bind_r with (n1 := KGZ) (n2 := 0);
      [apply MokTickKitSA.TK_hput| intros _; first [apply MokTickKitSA.TK_ret' | apply MokTickKitSA.TK_ret]| lia| lia].
  Qed.

   
  Theorem MUT_TICK_SA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T
      (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT) 27%N.
  Proof.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TICK_T_of_TK _ _ 27%N KGZ); [| mut_kz].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_mono _ OKHd _ KGZ KGZ);
      [intros d Hd; exact Hd| exact TKP_op27| lia].
  Qed.

  

  Lemma ad_rec27 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepDA.arm_dinvA
      (fun _ : N => retD 0%Z)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV).
  Proof.
    constructor.
    - intros k _ _ d s [Hd _]. unfold retD, mret. cbn. exact Hd.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.ad_kill_def_instA RESV).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.ad_kill_inf_instA RESV).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepGzA.ad_kill_gz_instA RESV
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWfPf.gzclose_run_nowf_pf).
  Qed.

  Theorem MUT_SYSOK : forall Xdrv d s, CAPS Xdrv d -> SOKPRE d ->
    Keeps.tall (fun p => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p))
                         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkD.sys_ok
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t (snd (fst p)))))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N d s).
  Proof.
    intros Xdrv d s _ HS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA in HS.
    destruct HS as [[Hd [Hr Hp]] Hok].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb Pos.eqb].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepSA.op27_JA RESV _ _ _ _ ad_rec27) as H27.
    apply MokTickKitSA.tall_conj.
    - exact (H27 d Hd Hp Hr d s eq_refl).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkOpsDA.KSOK_27A RESV d s (conj (conj Hd (conj Hr Hp)) Hok)).
  Qed.

  

  #[local] Notation MDx := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD PStateA aptr ZT ZOBJ).

  Lemma k2_pure_r : forall (A0 B0 : DS -> Prop) (Pp : Prop) {X} (m : MDx X),
    (Pp -> MokTickKitSA.KEEPS2 A0 B0 m) -> MokTickKitSA.KEEPS2 (fun d => A0 d /\ Pp) B0 m.
  Proof. intros A0 B0 Pp X m Hm d s [Ha Hp]. exact (Hm Hp d s Ha). Qed.

  Lemma keepsr_bindR : forall (F1 : DS -> Prop) {X Y} (Q1 : X -> DS -> Prop) (Q2 : Y -> DS -> Prop) (m : MDx X) (f : X -> MDx Y),
    MokTickKitSA.KEEPSR F1 Q1 m -> (forall x, MokTickKitSA.KEEPSR (Q1 x) Q2 (f x)) -> MokTickKitSA.KEEPSR F1 Q2 (bindD m f).
  Proof.
    intros F1 X Y Q1 Q2 m f Hm Hf d s Hd. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s Hd)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

  Lemma keepsr_choice27 : forall (F : DS -> Prop) n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ (n <> 0%N -> (r < n)%N))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) n).
  Proof.
    intros F n HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice.
    eapply MokTickKitSA.KEEPSR_bind2;
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_u8; exact HF|]. intros b.
    apply MokTickKitSA.KEEPSR_ret'. intros d Hd. split; [exact Hd|].
    intros Hn. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction|]. apply N.mod_lt. exact Hn.
  Qed.

  Lemma keepsr_fill27 : forall (F : DS -> Prop) n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok r)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill (St:=PStateA) (ptr:=aptr) (T:=ZT) (H:=ZOBJ) n).
  Proof.
    intros F n HF d s Hd. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill, pureD, mret. cbn.
    destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x] eqn:E. cbn.
    assert (Hb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok bs).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.fill_bytes_ok (N.to_nat n) (d_rng d) []
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_nil) as Hb0.
      replace bs with (fst (fill_bytes (N.to_nat n) (d_rng d) [])) by (rewrite E; reflexivity). exact Hb0. }
    split; [| exact Hb].
    apply (HF d); [exact Hd|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq. repeat split; reflexivity.
  Qed.

  Lemma caps_keeps27 : forall Xdrv, MokTickKitSA.KEEPS2
      (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d) (CAPS Xdrv)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N).
  Proof.
    intros Xdrv. pose proof (FL Xdrv) as HF.
    assert (HG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable
                   (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
        [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.fl_vm; exact HF
        | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb Pos.eqb].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.op_mutateS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. cbv beta zeta.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_flag; exact HG|]. intros kf.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_choice; exact HG|]. intros mode.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_hget; exact HG|]. intros g.
    match goal with |- MokTickKitSA.KEEPS2 _ _ (match ?x with _ => _ end) => destruct x as [[src sn]|] end;
      [| apply MokTickKitSA.KEEPS2_ret'; intros d [Hc _]; exact Hc].
    match goal with |- MokTickKitSA.KEEPS2 _ _ (if ?b then _ else _) => destruct b end;
      [apply MokTickKitSA.KEEPS2_ret'; intros d [Hc _]; exact Hc|].
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_u16; exact HG|]. intros o16.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.HR d));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_u16; exact HG|]. intros l16.
    eapply MokTickKitSA.KEEPSR_bind; [exact (keepsr_choice27 _ 255 HG)|]. intros mk.
    apply k2_pure_r. intros Hmk. specialize (Hmk ltac:(discriminate)).
    eapply MokTickKitSA.KEEPSR_bind;
      [exact (MokTickKitSA.KEEPSR_dup_fl _ _ _ Xdrv (CAPS Xdrv) (fun z => 0 <= z /\ z + 64 < 2 ^ 31) _ _ HF)|]. intros c.
    destruct c as [copy|]; [| apply MokTickKitSA.KEEPS2_ret'; intros d [[Hc _] _]; exact Hc].
    apply k2_pure_r. intros Hcp. specialize (Hcp copy eq_refl).
    assert (Hb : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok copy).
    { rewrite Hcp. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
        [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.map_byte_of_bytes _)|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.repeatN_repeat.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_repeat. lia. }
    eapply MokTickKitSA.KEEPSR_bind with
      (Q := fun r (d : DS) => (CAPS Xdrv d /\ (fun z => 0 <= z /\ z + 64 < 2 ^ 31) (d_alloc_n d))
                              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst r)).
    { cbv beta zeta.
      match goal with |- MokTickKitSA.KEEPSR _ _ (if ?b then _ else _) => destruct b end.
      { apply MokTickKitSA.KEEPSR_ret'. intros d Hd. split; [exact Hd|]. cbn [fst].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_set_nthN; [exact Hb|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.lxor_byte;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_nthN; [exact Hb| lia]| lia]. }
      match goal with |- MokTickKitSA.KEEPSR _ _ (if ?b then _ else _) => destruct b end.
      { cbv zeta. eapply keepsr_bindR; [exact (keepsr_fill27 _ _ HG)|]. intros fb.
        apply MokTickKitSA.KEEPSR_ret'. intros d [Hd Hfb]. split; [exact Hd|]. cbn [fst].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_firstn; exact Hb|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
          [exact Hfb| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_skipn; exact Hb]. }
      apply MokTickKitSA.KEEPSR_ret'. intros d Hd. split; [exact Hd| exact Hb]. }
    intros r. destruct r as [copy' lenr]. cbv beta iota.
    apply k2_pure_r. intros Hb'. cbn [fst] in Hb'.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ (fun z => 0 <= z /\ z + 64 < 2 ^ 31) (d_alloc_n d)));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_note; exact HG|]. intros _.
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => CAPS Xdrv d /\ (fun z => 0 <= z /\ z + 64 < 2 ^ 31) (d_alloc_n d)));
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_report; exact HG|]. intros _.
    apply (MokTickKitSA.KEEPS2_bind _ (CAPS Xdrv)).
    - eapply MokTickKitSA.KEEPS2_conseq with
        (F1 := fun d => CAPS Xdrv d /\ 0 <= d_alloc_n d /\ d_alloc_n d + KGZ < 2 ^ 31) (F2 := CAPS Xdrv).
      + intros d (Hc & H0 & H1). split; [exact Hc| split; [exact H0| mut_kz]].
      + intros d Hd. exact Hd.
      + eapply MokTickKitSA.KEEPS2_hput_fl; [exact HF| | | ].
        * destruct kf; reflexivity.
        * destruct kf; cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW]; lia.
        * exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hbytes_obj_of_kind _ _ _ Hb').
    - intros _. apply MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.

   
  Theorem MUT_CAPS_SA : forall Xdrv d s, CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 64 < 2 ^ 31 ->
    Keeps.tall (fun p => CAPS Xdrv (snd (fst p))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N d s).
  Proof. intros Xdrv d s Hc H0 H1. exact (caps_keeps27 Xdrv d s (conj Hc (conj H0 H1))). Qed.

  

  #[local] Notation DBm := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation WTA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA.
  Ltac mut_kz2 := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S in *; lia.
  Ltac mut_side := first [ exact IOR | exact RPR | exact OWNA_so
                         | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.amalloc_rule_of_fds
                                    NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF) ].

  Lemma mut_arm27_DB : forall Xdrv kb d00,
    dspecT (DBm Xdrv kb (7 + KGZ + 1) (fun d => CAPS Xdrv d /\ WTA 0 d00 d))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step TGT 27%N)
           (fun _ => DBm Xdrv kb 0 (fun d => CAPS Xdrv d /\ WTA KGZ d00 d)).
  Proof.
    intros Xdrv kb d00.
    assert (Hv0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable (fun d => CAPS Xdrv d /\ WTA 0 d00 d)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
        [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.fl_vm; exact (FL Xdrv)
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb Pos.eqb].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.op_mutateS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. cbv beta zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_flag; first [exact Hv0| mut_side]|]. intros kf.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_choice; first [exact Hv0| mut_side]|]. intros mode.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_hget; first [exact Hv0| mut_side]|]. intros g.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (match ?x with _ => _ end) _ =>
      destruct x as [[src sn]|] end.
    2: { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [mut_kz2|].
         intros d [Hc Hw]. split; [exact Hc| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono; [exact Hw| mut_kz2]]. }
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [mut_kz2|].
      intros d [Hc Hw]. split; [exact Hc| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono; [exact Hw| mut_kz2]]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_u16; first [exact Hv0| mut_side]|]. intros o16.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_u16; first [exact Hv0| mut_side]|]. intros l16.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.choice_res; first [exact Hv0| mut_side]|]. intros mk. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_r. intros Hmk. specialize (Hmk ltac:(discriminate)).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dup_resa;
         first [ mut_kz2
               | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.alaws_WTA;
                  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws_alaws; exact (FL Xdrv))
               | mut_side]|].
    intros cpy. cbv beta.
    destruct cpy as [copy|].
    2: { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB _].
         split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB|].
         destruct HB as (HD & [Hc Hw] & HB1 & HB2). split; [exact HD|].
         split; [split; [exact Hc| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono; [exact Hw| mut_kz2]]|].
         split; [mut_kz2| exact HB2]. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_r. intros Hcp. specialize (Hcp copy eq_refl).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun r d s mo RNG A k =>
      DBm Xdrv kb (7 + KGZ) (fun d => CAPS Xdrv d /\ WTA 0 d00 d) d s mo RNG A k
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (fst r)).
    { match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| split; [exact HB|]]. cbn [fst].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_set_nthN; [exact Hcp|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.lxor_byte;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_nthN; [exact Hcp| lia]| lia]. }
      match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.fill_res; first [exact Hv0| mut_side]|]. intros fb.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB Hfb].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| split; [exact HB|]]. cbn [fst].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
          [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_firstn; exact Hcp|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok_app;
          [exact Hfb| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.bytes_ok_skipn; exact Hcp]. }
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| split; [exact HB| exact Hcp]]. }
    intros [copy' lenr]. cbv beta iota. cbn [fst].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_r. intros Hb'.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_note; first [exact Hv0| mut_side]|]. intros ?.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_report; first [exact Hv0| mut_side]|]. intros ?.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hput_DB with (c := 7) (F := CAPS Xdrv) (k := 0) (d00 := d00).
      all: try lia.
      all: try exact (FL Xdrv).
      all: try (destruct kf; reflexivity).
      all: try (destruct kf; cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW]; lia).
      all: try exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.hbytes_obj_of_kind _ _ _ Hb').
      all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX,
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
      all: try mut_side. }
    intros ?. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [lia|].
    intros d [Hc Hw]. split; [exact Hc| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono; [exact Hw| mut_kz2]].
  Qed.

   
  Theorem MUT_ACCT_SA : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 27%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31)
           (dtD_step TGT 27%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pt. intros d00.
    assert (HKS : KS_SA 27%N = 7 + KGZ + 1) by reflexivity.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq; [exact (mut_arm27_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1).
      split; [exact HD|].
      split; [split; [exact HC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_start; split; assumption]|].
      split; [lia| exact Hkb].
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.
End ArmsAllSA.
