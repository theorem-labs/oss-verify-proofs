(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg TrampSysStmtSA RTlsA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShzHeapA.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzMallocCalleeSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section GzMallocCalleePfA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

  Local Notation psegsA := DASImg.psegsAS.
  Local Notation clientA := (AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)).
  
  Definition writes (a : Z) := A_tmallocStmt.tm_XA a \/ AddrAS.d_sc_io <= a < AddrAS.d_sc_io + 32769.
  Local Notation XT := writes.

   
  Lemma gzm_apres_magree : forall LBs sp m m',
    GzCallInstSA.gzc_apresA AI LBs sp XT m m' ->
    DrvAgree.magree psegsA (fun a => clientA LBs sp a /\ ~ XT a) m m'.
  Proof. intros LBs sp m m' H a Ha (Ca & NX). exact (H a Ha Ca NX). Qed.

   
  Lemma gzm_xt_low : forall a, XT a -> 0 <= a < AsanEmbed.ASHOFF.
  Proof.
    intros a H. unfold writes, A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in H.
    assert (B1 : 0 <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 12 <= AsanEmbed.ASHOFF) by (vm_compute; split; discriminate).
    assert (B2 : 0 <= errno_addr (Z_to_bv 64 RTlsA.RATP_A)
                 /\ errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <= AsanEmbed.ASHOFF) by (vm_compute; split; discriminate).
    assert (io : 0 <= AddrAS.d_sc_io /\ AddrAS.d_sc_io + 32769 <= AsanEmbed.ASHOFF) by (vm_compute; split; discriminate).
    lia.
  Qed.

   
  Lemma gzm_shad_out : forall y, 0 <= y -> ~ XT (AsanEmbed.shad y).
  Proof.
    intros y Hy H. pose proof (gzm_xt_low _ H) as B. rewrite Shadow.shad_div in B.
    assert (0 <= y / 8) by (Z.div_mod_to_equations; lia). lia.
  Qed.

   
  Lemma gzm_xt_img : forall a, XT a -> 0 <= a < ABase.AIMG_HI.
  Proof.
    intros a H. unfold writes, A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in H.
    assert (B1 : 0 <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 12 <= ABase.AIMG_HI) by (vm_compute; split; discriminate).
    assert (B2 : 0 <= errno_addr (Z_to_bv 64 RTlsA.RATP_A)
                 /\ errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <= ABase.AIMG_HI) by (vm_compute; split; discriminate).
    assert (io : 0 <= AddrAS.d_sc_io /\ AddrAS.d_sc_io + 32769 <= ABase.AIMG_HI) by (vm_compute; split; discriminate).
    lia.
  Qed.

   
  Ltac gzm_apart A n :=
    let D1 := fresh "D1" in let D2 := fresh "D2" in
    assert (D1 : (A + n <=? DASImg.PAEF_BLOCK + 8) || (DASImg.PAEF_BLOCK + 12 <=? A) = true) by (vm_compute; reflexivity);
    assert (D2 : (A + n <=? errno_addr (Z_to_bv 64 RTlsA.RATP_A))
                 || (errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <=? A) = true) by (vm_compute; reflexivity);
    let io := fresh "io" in
    assert (io : (A + n <=? AddrAS.d_sc_io) || (AddrAS.d_sc_io + 32769 <=? A) = true) by (vm_compute; reflexivity);
    apply orb_true_iff in io; rewrite !Z.leb_le in io;
    apply orb_true_iff in D1; apply orb_true_iff in D2; rewrite !Z.leb_le in D1, D2.

   
  Hypothesis gzc_aci_rauxvA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= DASImg.RAUXV_CELL /\ DASImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_sysA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.
  Hypothesis gzc_glob_keepH : forall m m' : word -> option byte, GzCallInstSA.gzc_glob_shzA m ->
    (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsA m (wa (shadow_of a)) <> None -> wview psegsA m' (wa (shadow_of a)) <> None)) ->
    GzCallInstSA.gzc_glob_shzA m'.
  

  Hypothesis gzc_aci_strerrA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE + 8 <= snd iv.
   
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP + 16) [C4 (Z_to_bv 64 0)].

   
  Lemma gzm_rauxv_keep : forall LBs sp m m' B,
    GzCallInstSA.gzc_rauxv_okA m B -> GzCallInstSA.gzc_apresA AI LBs sp XT m m' -> sp <= B -> ATOP <= sp ->
    GzCallInstSA.gzc_rauxv_okA m' B.
  Proof.
    intros LBs sp m m' B H AP SB AS.
    pose proof (gzm_apres_magree LBs sp m m' AP) as MG.
    pose proof (GzCallInstSA.gzc_img_below) as IB.
    unfold RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 av)])) with 8 in Ha.
      split; [exact (GzCallInstSA.gzc_aci_client AI LBs sp DASImg.RAUXV_CELL 8 a gzc_aci_rauxvA Ha)|].
      intro X. unfold writes, A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X. gzm_apart DASImg.RAUXV_CELL 8. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha.
      rewrite u64s_length in Ha.
      split; [left; lia|]. intro X. pose proof (gzm_xt_img _ X). lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha.
      rewrite Mem.length_le8 in Ha.
      split; [left; lia|]. intro X. pose proof (gzm_xt_img _ X). lia.
  Qed.

   
  Lemma gzm_sys_keep : forall LBs sp m m' z,
    GzCallInstSA.gzc_sys_cellsA m z -> GzCallInstSA.gzc_apresA AI LBs sp XT m m' ->
    GzCallInstSA.gzc_sys_cellsA m' z.
  Proof.
    intros LBs sp m m' z H AP.
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzm_apres_magree LBs sp m m' AP) _ H).
    intros a Ha. pose proof gzc_aci_sysA as (iv & Hiv & H1 & H2).
    split.
    - right. left. unfold ABase.in_ranges. exists iv. split; [exact Hiv | lia].
    - intro X. unfold writes, A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X.
      gzm_apart (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
                (TrampSysStmt.SYS_END AddrAS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
      lia.
  Qed.

  

  Lemma gzm_strerr_keep : forall L RNG s LBs L' RNG' s' LBs' LBc sp m m' cnt,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> AMalloc_iface.AHEAP AI L' RNG' s' LBs' m' ->
    GzCallInstSA.gzc_apresA AI LBc sp XT m m' ->
    StrErrorStmtSA.strerror_cellsSA m (Z_to_bv 64 ABase.ATP) cnt ->
    StrErrorStmtSA.strerror_cellsSA m' (Z_to_bv 64 ABase.ATP) (Z_to_bv 64 0).
  Proof.
    intros L RNG s LBs L' RNG' s' LBs' LBc sp m m' cnt H H' AP B.
    pose proof (gzm_apres_magree LBc sp m m' AP) as MG.
    unfold StrErrorStmtSA.strerror_cellsSA in B |- *. destruct B as (B1 & B2 & _ & _).
    refine (conj _ (conj _ (conj _ _))).
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG B1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 AddrAS.f_strerror)])) with 8 in Ha.
      split; [exact (GzCallInstSA.gzc_aci_client AI LBc sp _ 8 a gzc_aci_strerrA Ha)|].
      intro X. unfold writes, A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X.
      gzm_apart constr:(AddrAS.d__ZN14__interception13real_strerrorE) 8. lia.
    - pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ H) as RR.
      pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ H') as RR'.
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI in RR, RR'.
      eapply RtCellsHeapA.rw_cells_keep; [exact B2|]. intros x Hx. cbn in Hx.
      apply RtCellsHeapA.rd_keep_none; [apply RR| apply RR']; lia.
    - assert (EK : StrErrorStmtSA.lsan_cnt (Z_to_bv 64 ABase.ATP) = ABase.ATP + 16) by (vm_compute; reflexivity).
      rewrite EK. exact (gzc_aheap_tp16A _ _ _ _ _ H').
    - vm_compute; reflexivity.
  Qed.

   
  Lemma gzm_glob_keep : forall LBs sp m m',
    GzCallInstSA.gzc_glob_shzA m -> GzCallInstSA.gzc_apresA AI LBs sp XT m m' -> GzCallInstSA.gzc_glob_shzA m'.
  Proof.
    intros LBs sp m m' H AP.
    apply (gzc_glob_keepH m m' H). intros a (iv & Hiv & Hr).
    pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as I1. pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as I0.
    pose proof GzCallInstSA.gzc_img_below as IB. pose proof (@ATOP_range rc) as R.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (A0 : 0 <= AsanEmbed.ASHOFF) by (vm_compute; discriminate).
    pose proof (GzCallInstSA.gzc_shad_below a ltac:(lia)) as SB.
    rewrite GzCallInstSA.gzc_shadow_of_shad. unfold GzCallInstSA.gzc_apresA in AP.
    apply (AP (AsanEmbed.shad a)).
    - rewrite Shadow.shad_div in SB |- *. Z.div_mod_to_equations. lia.
    - right. right. right. exists a. split; [|reflexivity].
      right. left. unfold ABase.in_ranges. exists iv. split; [exact Hiv | exact Hr].
    - apply gzm_shad_out. lia.
  Qed.

   
  Lemma gzm_stksh_keep : forall LBs sp m m' sp' D,
    stk_shz0 psegsA m sp' D -> stk_shw psegsA m sp' D -> GzCallInstSA.gzc_apresA AI LBs sp XT m m' ->
    ATOP <= sp' - D -> sp' <= 2 ^ 47 -> stk_shz0 psegsA m' sp' D /\ stk_shw psegsA m' sp' D.
  Proof.
    intros LBs sp m m' sp' D SZ SW AP LD S47.
    pose proof (gzm_apres_magree LBs sp m m' AP) as MG.
    pose proof (@ATOP_lo rc) as ALO.
    assert (CL : forall a, shadow_of (sp' - D) <= a < shadow_of (sp' - D) + Z.of_nat (nshz (sp' - D) D) ->
                 clientA LBs sp a /\ ~ XT a).
    { intros a Ha.
      assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity.
      unfold nshz, shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      split.
      - right. right. right.
        exists (Z.max (sp' - D) (8 * (a - AsanEmbed.ASHOFF))). split.
        + left. Z.div_mod_to_equations. lia.
        + rewrite Shadow.shad_div. Z.div_mod_to_equations. lia.
      - intro X. pose proof (gzm_xt_low _ X). Z.div_mod_to_equations. lia. }
    split.
    - unfold stk_shz0, shz0, u8ro in *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha.
      rewrite repeat_length in Ha. exact (CL a Ha).
    - unfold stk_shw, shw in *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. pose proof (Wr i Hi) as V.
      match type of V with
      | wview _ _ (wa ?x) <> None =>
          assert (XR : 0 <= x < 2 ^ 64
                       /\ shadow_of (sp' - D) <= x < shadow_of (sp' - D) + Z.of_nat (nshz (sp' - D) D)) by lia;
          destruct (MG x (proj1 XR) (CL x (proj2 XR))) as [_ WK]; exact (WK V)
      end.
  Qed.
End GzMallocCalleePfA.
