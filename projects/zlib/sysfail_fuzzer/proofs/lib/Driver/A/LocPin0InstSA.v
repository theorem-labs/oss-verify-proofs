(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg RTlsA ArmStmtSA ExitKitSA DispatchSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require UnregAS EkitPresAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Section Laws0.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable AHEAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                    list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock -> mem -> Prop.
  Variable apresS : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable LOCPS : Z.

  Definition GZA_LOCPIN0_APRES : Prop :=
    forall (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (sp : Z) (X : Z -> Prop) (m m' : mem),
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> apresS LBs sp X m m' ->
      (forall a, GzCallA.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a -> ~ X a) ->
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z),
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> ATOP <= lo -> GzCallA.gz_stk_chgA psegsS lo sp m m' ->
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_WR : Prop :=
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout)
           (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
           (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
           (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m ->
      ATOP + GzCallA.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> GzCallA.gz_wr_okA LBs lo sp W ->
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_EWR : Prop :=
    forall (m m' : mem) (tp : word),
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m tp -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m' tp.
  Definition GZA_LOCPIN0_SWR : Prop :=
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout)
           (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
           (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
           (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m tp -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA ->
      ATOP + GzCallA.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> GzCallA.gz_swr_okA errno_addrA sys_fpA LBs lo sp tp W ->
      LocPin0SA.gz_locale_pin0A psegsS LOCPS m' tp.
End Laws0.

 
Section Inst0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable gzc_LOCPA : Z.
  Hypothesis gzc_locp_imgA : 0 <= gzc_LOCPA /\ gzc_LOCPA + 48 <= ABase.AIMG_HI.
  Hypothesis gzc_locpin_xsysA :
    GzCallA.GZA_LOCPIN_XSYS GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Hypothesis gzc_aci_locale1A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= bv_unsigned (Z_to_bv 64 GzCallInstSA.gzc_RATPA) - 48
    /\ bv_unsigned (Z_to_bv 64 GzCallInstSA.gzc_RATPA) - 48 + 8 <= snd iv.
  Hypothesis gzc_aci_locale2A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= gzc_LOCPA + 40 /\ gzc_LOCPA + 40 + 8 <= snd iv.

  Lemma gzc_locpin0_apresA :
    GZA_LOCPIN0_APRES GzCallInstSA.gzc_psegsA (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_APRES. intros LBs sp X m m' H AP NX.
    refine (LocPin0SA.gz_locale_pin0A_magree _ _ _
              (fun a => AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a /\ ~ X a) m m' _ _ H).
    - intros a Ha [Ca Na]. exact (AP a Ha Ca Na).
    - intros a Fa. split; [|exact (NX a Fa)].
      unfold GzCallA.gz_locale_fpA in Fa. destruct Fa as [Fa|Fa].
      + exact (GzCallInstSA.gzc_aci_client AI LBs sp (bv_unsigned (Z_to_bv 64 GzCallInstSA.gzc_RATPA) - 48) 8 a
                 gzc_aci_locale1A ltac:(lia)).
      + exact (GzCallInstSA.gzc_aci_client AI LBs sp (gzc_LOCPA + 40) 8 a gzc_aci_locale2A ltac:(lia)).
  Qed.

  Lemma gzc_locpin0_frameA : GZA_LOCPIN0_FRAME GzCallInstSA.gzc_psegsA GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_FRAME. intros m m' lo sp H LA CHG.
    refine (LocPin0SA.gz_locale_pin0A_magree _ _ _ (fun a => ~ (lo <= a < sp)) m m'
              (GzCallInstSA.gzc_chg_magree lo sp m m' CHG) _ H).
    intros a Fa. pose proof GzCallInstSA.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    pose proof GzCallInstSA.gzc_img_below as IB. unfold GzCallA.gz_locale_fpA in Fa. lia.
  Qed.

  Lemma gzc_locpin0_wrA :
    GZA_LOCPIN0_WR GzCallInstSA.gzc_psegsA (AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    refine (LocPin0SA.gz_locale_pin0A_magree _ _ _ (GzCallInstSA.gzc_safeA sp) m m'
              (GzCallInstSA.gzc_wr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof GzCallInstSA.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    unfold GzCallA.gz_locale_fpA in Fa. lia.
  Qed.

  Lemma gzc_locpin0_ewrA :
    GZA_LOCPIN0_EWR GzCallInstSA.gzc_psegsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_EWR. intros m m' tp H TP MU WM. subst tp.
    refine (LocPin0SA.gz_locale_pin0A_magree _ _ _ GzCallInstSA.gzc_off_errnoA m m'
              (GzCallInstSA.gzc_ewr_magree m m' MU WM) _ H).
    intros a Fa F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. right. left. exact F.
  Qed.

  Lemma gzc_locpin0_swrA :
    GZA_LOCPIN0_SWR GzCallInstSA.gzc_psegsA (AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_errno_addrA
      GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_SWR. intros L RNG s LBs m m' lo sp W tp H HH TP LA S47 MU WM WR. subst tp.
    refine (LocPin0SA.gz_locale_pin0A_magree _ _ _ (GzCallInstSA.gzc_ssafeA sp) m m'
              (GzCallInstSA.gzc_swr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof GzCallInstSA.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    split; [unfold GzCallA.gz_locale_fpA in Fa; lia|]. split.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. left. exact F.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. right. left. exact F.
  Qed.
End Inst0.

 
Definition exit_kitSA0 (m : mem) : Prop :=
  ExitKitSA.exit_kitSA UnregAS.UPRE_SA m
  /\ LocPin0SA.gz_locale_pin0A DASImg.psegsAS AciLocaleSA.LOCP_SA m (Z_to_bv 64 RTlsA.RATP_A).

Lemma exit_kitSA0_kit : forall m, exit_kitSA0 m -> ExitKitSA.exit_kitSA UnregAS.UPRE_SA m.
Proof. intros m [H _]. exact H. Qed.

 
Lemma locale_fp_alibSA : forall a,
  GzCallA.gz_locale_fpA AciLocaleSA.LOCP_SA (Z_to_bv 64 RTlsA.RATP_A) a -> ~ ArmStmtSA.alib_w a.
Proof.
  intros a Fa. unfold GzCallA.gz_locale_fpA in Fa.
  assert (ER : bv_unsigned (Z_to_bv 64 RTlsA.RATP_A) = RTlsA.RATP_A) by (unfold RTlsA.RATP_A; vm_compute; reflexivity).
  rewrite ER in Fa.
  unfold ArmStmtSA.alib_w, ArmStmtSA.A_DSLC_LO, ArmStmtSA.A_DSLC_HI, RTlsA.RERRNO_A, RTlsA.RATP_A,
    AciLocaleSA.LOCP_SA in *.
  lia.
Qed.

 
Section Keep0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis ekit_aci0 : EkitPresAS.EKIT_ACI_SA AI.
  Hypothesis slot_aci0 : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= AciLocaleSA.LOCP_SA + 40 /\ AciLocaleSA.LOCP_SA + 40 + 8 <= snd iv.

  Lemma exit_kit_pres0SA : forall F W (m m' : mem),
    ArmStmtSA.presFA AI F W m m' -> EkitPresAS.upre_windowsSA m' -> exit_kitSA0 m -> exit_kitSA0 m'.
  Proof.
    intros F W m m' P WIN [K Z0]. split.
    - exact (EkitPresAS.exit_kit_presSA AI F W m m' ekit_aci0 P WIN K).
    - refine (LocPin0SA.gz_locale_pin0A_magree _ _ _
                (GzCallA.gz_locale_fpA AciLocaleSA.LOCP_SA (Z_to_bv 64 RTlsA.RATP_A)) m m' _ (fun a Ha => Ha) Z0).
      apply (EkitPresAS.presFA_magreeSA AI F W m m' _ P).
      intros a Fa. split; [| exact (locale_fp_alibSA a Fa)].
      pose proof Fa as Fa'. unfold GzCallA.gz_locale_fpA in Fa'.
      assert (ER : bv_unsigned (Z_to_bv 64 RTlsA.RATP_A) = RTlsA.RATP_A)
        by (unfold RTlsA.RATP_A; vm_compute; reflexivity).
      rewrite ER in Fa'. destruct Fa' as [Fa'|Fa'].
      + apply ekit_aci0. unfold EkitPresAS.ekit_addrSA. right. left. unfold ExitKitSA.locale_tlsSA. exact Fa'.
      + destruct slot_aci0 as (iv & Hiv & H1 & H2). exists iv. split; [exact Hiv| lia].
  Qed.

  Lemma EXIT_KIT_KEEP_lawSA0_inst : DispatchSA.EXIT_KIT_KEEP_lawA AI exit_kitSA0.
  Proof.
    intros F W m m' K P Gm. exact (exit_kit_pres0SA F W m m' P (EkitPresAS.glob_upre_windowsSA m' Gm) K).
  Qed.
End Keep0.
