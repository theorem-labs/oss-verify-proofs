(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg RTlsA ArmStmtSAU ExitKitSAU DispatchSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS EkitPresAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Section Laws0.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable AHEAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate ->
                    list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> mem -> Prop.
  Variable apresS : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable LOCPS : Z.

  Definition GZA_LOCPIN0_APRES : Prop :=
    forall (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (sp : Z) (X : Z -> Prop) (m m' : mem),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> apresS LBs sp X m m' ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a -> ~ X a) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_stk_chgA psegsS lo sp m m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_WR : Prop :=
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
           (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
           (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
           (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m ->
      ATOP + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_wr_okA LBs lo sp W ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN0_EWR : Prop :=
    forall (m m' : mem) (tp : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m tp -> tp = Z_to_bv 64 RATPA ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsS m m' ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m' tp.
  Definition GZA_LOCPIN0_SWR : Prop :=
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
           (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
           (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
           (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m tp -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA ->
      ATOP + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_swr_okA errno_addrA sys_fpA LBs lo sp tp W ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A psegsS LOCPS m' tp.
End Laws0.

 
Section Inst0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable gzc_LOCPA : Z.
  Hypothesis gzc_locp_imgA : 0 <= gzc_LOCPA /\ gzc_LOCPA + 48 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
  Hypothesis gzc_locpin_xsysA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_LOCPIN_XSYS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_sched_fpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_errno_addrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_sys_fpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Hypothesis gzc_aci_locale1A : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA) - 48
    /\ bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA) - 48 + 8 <= snd iv.
  Hypothesis gzc_aci_locale2A : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= gzc_LOCPA + 40 /\ gzc_LOCPA + 40 + 8 <= snd iv.

  Lemma gzc_locpin0_apresA :
    GZA_LOCPIN0_APRES OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_psegsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_apresA AI) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_APRES. intros LBs sp X m m' H AP NX.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _
              (fun a => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) LBs sp a /\ ~ X a) m m' _ _ H).
    - intros a Ha [Ca Na]. exact (AP a Ha Ca Na).
    - intros a Fa. split; [|exact (NX a Fa)].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa. destruct Fa as [Fa|Fa].
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_aci_client AI LBs sp (bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA) - 48) 8 a
                 gzc_aci_locale1A ltac:(lia)).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_aci_client AI LBs sp (gzc_LOCPA + 40) 8 a gzc_aci_locale2A ltac:(lia)).
  Qed.

  Lemma gzc_locpin0_frameA : GZA_LOCPIN0_FRAME OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_psegsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_FRAME. intros m m' lo sp H LA CHG.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _ (fun a => ~ (lo <= a < sp)) m m'
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_chg_magree lo sp m m' CHG) _ H).
    intros a Fa. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_img_below as IB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa. lia.
  Qed.

  Lemma gzc_locpin0_wrA :
    GZA_LOCPIN0_WR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_psegsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_safeA sp) m m'
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_wr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa. lia.
  Qed.

  Lemma gzc_locpin0_ewrA :
    GZA_LOCPIN0_EWR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_psegsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_errno_addrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_EWR. intros m m' tp H TP MU WM. subst tp.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_off_errnoA m m'
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_ewr_magree m m' MU WM) _ H).
    intros a Fa F. apply (gzc_locpin_xsysA a Fa). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA. right. left. exact F.
  Qed.

  Lemma gzc_locpin0_swrA :
    GZA_LOCPIN0_SWR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_psegsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_errno_addrA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_sys_fpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GZA_LOCPIN0_SWR. intros L RNG s LBs m m' lo sp W tp H HH TP LA S47 MU WM WR. subst tp.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_ssafeA sp) m m'
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_swr_magree AI L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa; lia|]. split.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA. left. exact F.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_xsysA. right. left. exact F.
  Qed.
End Inst0.

 
Definition exit_kitSAU0 (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU m (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A).

Lemma exit_kitSAU0_kit : forall m, exit_kitSAU0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.exit_kitSAU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.UnregAS.UPRE_SAU m.
Proof. intros m [H _]. exact H. Qed.

 
Lemma locale_fp_alibSAU : forall a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.alib_w a.
Proof.
  intros a Fa. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa.
  assert (ER : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A; vm_compute; reflexivity).
  rewrite ER in Fa.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.alib_w, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU in *.
  lia.
Qed.

 
Section Keep0.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis ekit_aci0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.EKIT_ACI_SAU AI.
  Hypothesis slot_aci0 : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU + 40 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU + 40 + 8 <= snd iv.

  Lemma exit_kit_pres0SAU : forall F W (m m' : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.presFA AI F W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.upre_windowsSAU m' -> exit_kitSAU0 m -> exit_kitSAU0 m'.
  Proof.
    intros F W m m' P WIN [K Z0]. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.exit_kit_presSAU AI F W m m' ekit_aci0 P WIN K).
    - refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LocPin0SAU.gz_locale_pin0A_magree _ _ _
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.LOCP_SAU (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)) m m' _ (fun a Ha => Ha) Z0).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.presFA_magreeSAU AI F W m m' _ P).
      intros a Fa. split; [| exact (locale_fp_alibSAU a Fa)].
      pose proof Fa as Fa'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_locale_fpA in Fa'.
      assert (ER : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A; vm_compute; reflexivity).
      rewrite ER in Fa'. destruct Fa' as [Fa'|Fa'].
      + apply ekit_aci0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.ekit_addrSAU. right. left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ExitKitSAU.locale_tlsSAU. exact Fa'.
      + destruct slot_aci0 as (iv & Hiv & H1 & H2). exists iv. split; [exact Hiv| lia].
  Qed.

  Lemma EXIT_KIT_KEEP_lawSAU0_inst : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DispatchSAU.EXIT_KIT_KEEP_lawA AI exit_kitSAU0.
  Proof.
    intros F W m m' K P Gm. exact (exit_kit_pres0SAU F W m m' P (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.EkitPresAS.glob_upre_windowsSAU m' Gm) K).
  Qed.
End Keep0.
