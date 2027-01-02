(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ArmStmtSAU ExitKitSAU
  GzCallAU LocPin0SAU LocPin0InstSAU RTlsA StdioFilesA ShadowA RDriver_ifaceXSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AInstanceMSAU
  AMalloc_iface AciLocaleSAU Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA A_mnTopA SysfailMainStmtAU A_mnBrE
  A_mnPenvA A_mnDiagFpC A_mnDiagFwP ASpMainIS EkitPresAS UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Import ListNotations.
Open Scope Z_scope.

Section Concrete.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).

  Local Ltac covered :=
    rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
  Local Ltac interval H :=
    rewrite AInstanceFSAU.AI_SA_aci;
    apply (GlobalShadowAU.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity.

  Lemma locale_range : forall a,
    GzCallAU.gz_locale_fpA AciLocaleSAU.LOCP_SAU (Z_to_bv 64 RTlsA.RATP_A) a ->
    ABase.in_ranges CI a.
  Proof.
    intros a H. unfold GzCallAU.gz_locale_fpA in H.
    change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in H.
    destruct H as [H|H]; interval H.
  Qed.

  Lemma ekeep_main : forall m m', LocPin0InstSAU.exit_kitSAU0 m ->
    StdioFilesA.stderr_file m' ->
    DrvAgree.magree DAUSImg.psegsAUS (A_mnBrE.mn_ekeep AI) m m' ->
    LocPin0InstSAU.exit_kitSAU0 m'.
  Proof.
    intros m m' [K pin] err AG. split.
    - exact (ASpMainIS.EK_I m m' K err AG).
    - eapply (LocPin0SAU.gz_locale_pin0A_magree _ _ _ _ m m' AG); [|exact pin].
      intros a H. left. split; [exact (locale_range a H)|].
      intro writes. apply ASpMainIS.mn_iw_lit in writes.
      unfold GzCallAU.gz_locale_fpA in H.
      change (bv_unsigned (Z_to_bv 64 RTlsA.RATP_A)) with RTlsA.RATP_A in H.
      unfold SysfailMainStmtAU.A_READ_STAGE, SysfailMainStmtAU.A_READ_STAGE_LEN,
        DAUSImg.PAEF_BLOCK, RTlsA.RERRNO_A, AciLocaleSAU.LOCP_SAU, RTlsA.RATP_A in *.
      lia.
  Qed.

  Lemma ekeep_run : forall m m', LocPin0InstSAU.exit_kitSAU0 m -> ArmStmtSAU.glob_shzSAU m' ->
    DrvAgree.magree DAUSImg.psegsAUS (fun a => ABase.in_ranges CI a /\ ~ ArmStmtSAU.alib_w a) m m' ->
    LocPin0InstSAU.exit_kitSAU0 m'.
  Proof.
    intros m m' [K pin] globals AG. split.
    - apply (EkitPresAS.exit_kit_agreeSAU m m'); [|exact (EkitPresAS.glob_upre_windowsSAU m' globals)|exact K].
      intros a bounds H. apply (AG a bounds). split; [|exact (EkitPresAS.ekit_alibSAU a H)].
      unfold EkitPresAS.ekit_addrSAU, ExitKitSAU.exit_cell_addrSAU, ExitKitSAU.locale_tlsSAU in H.
      repeat match type of H with _ \/ _ => destruct H as [H|H] end; interval H.
    - eapply (LocPin0SAU.gz_locale_pin0A_magree _ _ _ _ m m' AG); [|exact pin].
      intros a H. split; [exact (locale_range a H)|exact (LocPin0InstSAU.locale_fp_alibSAU a H)].
  Qed.

  Definition driver RESV runD :=
    RDriver_ifaceXSAU.target_call RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True).

  Definition driver_with_slot RESV runD :=
    DriverSlotsA.target true RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True).

  Theorem main_cli_for (with_slot : bool) : forall RESV runD,
    DriverSlotsA.target with_slot RESV AI DriverRuntimeKitA.kit runD (fun _ _ => True) ->
    DriverSlotsA.main with_slot RESV runD AI ArmStmtSAU.glob_shzSAU DriverRuntimeKitA.kit.
  Proof.
    intros RESV runD TR. apply A_mnTopA.amain_okA.
    all: try (solve [covered]).
    - intros a [H|H]; change (ABase.in_ranges CI a); interval H.
    - intros a [H|H]; change (ABase.in_ranges CI a); interval H.
    - intros m m' K err AG. apply (DriverRuntimeKitA.extend_main m m' K AG).
      exact (ekeep_main m m' (DriverRuntimeKitA.original m K) err AG).
    - intros m m' G AG. apply (GlobalShadowAU.gs_frame_AI_SA m m' G).
      intros a H. apply AG; [|exists a; auto].
      destruct H as (iv & Hin & bounds). rewrite AInstanceFSAU.AI_SA_aci in Hin.
      pose proof (AInstanceMSAU.aci_ok1 iv Hin) as [lo hi].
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
    - rewrite AInstanceFSAU.AI_SA_E. exact SmOcc6a.stack_malloc_occ6a_5.
  Qed.
  Theorem main_cli : forall RESV runD,
    driver RESV runD ->
    SysfailMainStmtAU.amain_stmtA RESV runD AI ArmStmtSAU.glob_shzSAU DriverRuntimeKitA.kit.
  Proof. exact (main_cli_for false). Qed.
End Concrete.
