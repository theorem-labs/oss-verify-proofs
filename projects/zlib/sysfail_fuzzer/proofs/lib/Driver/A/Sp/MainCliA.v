(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverSlotsA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg ArmStmtSA ExitKitSA
  GzCallA LocPin0SA LocPin0InstSA RTlsA StdioFilesA ShadowA RDriver_ifaceXSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AInstanceMSA
  AMalloc_iface AciLocaleSA Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA A_mnTopA A_mainStmt A_mnBrE
  A_mnPenvA A_mnDiagFpC A_mnDiagFwP ASpMainIS EkitPresAS UnregAS AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA.
Import ListNotations.
Open Scope Z_scope.

Section Concrete.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).

  Local Ltac covered :=
    rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity.
  Local Ltac interval H :=
    rewrite AInstanceFSA.AI_SA_aci;
    apply (AciRowsSA.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity.

  Lemma locale_range : forall a,
    GzCallA.gz_locale_fpA AciLocaleSA.LOCP_SA (Z_to_bv 64 RTlsA.RATP_A) a ->
    ABase.in_ranges CI a.
  Proof.
    intros a H. unfold GzCallA.gz_locale_fpA in H.
    change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in H.
    destruct H as [H|H]; interval H.
  Qed.

  Lemma ekeep_main : forall m m', LocPin0InstSA.exit_kitSA0 m ->
    StdioFilesA.stderr_file m' ->
    DrvAgree.magree DASImg.psegsAS (A_mnBrE.mn_ekeep AI) m m' ->
    LocPin0InstSA.exit_kitSA0 m'.
  Proof.
    intros m m' [K pin] err AG. split.
    - exact (ASpMainIS.EK_I m m' K err AG).
    - eapply (LocPin0SA.gz_locale_pin0A_magree _ _ _ _ m m' AG); [|exact pin].
      intros a H. left. split; [exact (locale_range a H)|].
      intro writes. apply ASpMainIS.mn_iw_lit in writes.
      unfold GzCallA.gz_locale_fpA in H.
      change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in H.
      unfold A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN,
        DASImg.PAEF_BLOCK, RTlsA.RERRNO_A, AciLocaleSA.LOCP_SA, RTlsA.RATP_A in *.
      lia.
  Qed.

  Lemma ekeep_run : forall m m', LocPin0InstSA.exit_kitSA0 m -> ArmStmtSA.glob_shzSA m' ->
    DrvAgree.magree DASImg.psegsAS (fun a => ABase.in_ranges CI a /\ ~ ArmStmtSA.alib_w a) m m' ->
    LocPin0InstSA.exit_kitSA0 m'.
  Proof.
    intros m m' [K pin] globals AG. split.
    - apply (EkitPresAS.exit_kit_agreeSA m m'); [|exact (EkitPresAS.glob_upre_windowsSA m' globals)|exact K].
      intros a bounds H. apply (AG a bounds). split; [|exact (EkitPresAS.ekit_alibSA a H)].
      unfold EkitPresAS.ekit_addrSA, ExitKitSA.exit_cell_addrSA, ExitKitSA.locale_tlsSA in H.
      repeat match type of H with _ \/ _ => destruct H as [H|H] end; interval H.
    - eapply (LocPin0SA.gz_locale_pin0A_magree _ _ _ _ m m' AG); [|exact pin].
      intros a H. split; [exact (locale_range a H)|exact (LocPin0InstSA.locale_fp_alibSA a H)].
  Qed.

  Definition driver RESV runD :=
    RDriver_ifaceXSA.target_call RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True).

  Definition driver_with_slot RESV runD :=
    DriverSlotsA.target true RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True).

  Theorem main_cli_for (with_slot : bool) : forall RESV runD,
    DriverSlotsA.target with_slot RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True) ->
    DriverSlotsA.main with_slot RESV runD AI ArmStmtSA.glob_shzSA DriverRuntimeKitA.kit.
  Proof.
    intros RESV runD TR. apply A_mnTopA.amain_okA.
    all: try (solve [covered]).
    - intros a [H|H]; change (ABase.in_ranges CI a); interval H.
    - intros a [H|H]; change (ABase.in_ranges CI a); interval H.
    - intros m m' K err AG. apply (DriverRuntimeKitA.extend_main m m' K AG).
      exact (ekeep_main m m' (DriverRuntimeKitA.original m K) err AG).
    - intros m m' G AG. apply (GlobalShadowA.gs_frame_AI_SA m m' G).
      intros a H. apply AG; [|exists a; auto].
      destruct H as (iv & Hin & bounds). rewrite AInstanceFSA.AI_SA_aci in Hin.
      pose proof (AInstanceMSA.aci_ok1 iv Hin) as [lo hi].
      unfold ABase.AIMG_HI in hi. unfold ShadowA.shadow_of, ShadowA.SHB.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      change (2 ^ 64) with 18446744073709551616.
      Z.div_mod_to_equations. lia.
    - exact A_mnDiagFpC.afprintf_diag_closedA.
    - exact A_mnDiagFwP.afwrite_diag_okA.
    - intros m H; exact (proj1 H).
    - intros m m' K globals AG. apply (DriverRuntimeKitA.extend_run m m' K AG).
      exact (ekeep_run m m' (DriverRuntimeKitA.original m K) globals AG).
    - exact TR.
    - rewrite AInstanceFSA.AI_SA_E. exact SmOcc6a.stack_malloc_occ6a_5.
  Qed.
  Theorem main_cli : forall RESV runD,
    driver RESV runD ->
    A_mainStmt.amain_stmtA RESV runD AI ArmStmtSA.glob_shzSA DriverRuntimeKitA.kit.
  Proof. exact (main_cli_for false). Qed.
End Concrete.
