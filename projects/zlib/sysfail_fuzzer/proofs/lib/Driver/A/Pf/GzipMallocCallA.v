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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipMallocNativeSpecA GzipMallocSpecA.
Import ListNotations.
Open Scope Z_scope.

Section GzMallocCalleePfA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

  Local Notation psegsA := DASImg.psegsAS.
  Local Notation clientA := (AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)).
  Local Notation XT := A_tmallocStmt.tm_XA.

   
  Lemma gzm_apres_magree : forall LBs sp m m',
    GzCallInstSA.gzc_apresA AI LBs sp XT m m' ->
    DrvAgree.magree psegsA (fun a => clientA LBs sp a /\ ~ XT a) m m'.
  Proof. intros LBs sp m m' H a Ha (Ca & NX). exact (H a Ha Ca NX). Qed.

   
  Lemma gzm_xt_low : forall a, XT a -> 0 <= a < AsanEmbed.ASHOFF.
  Proof.
    intros a H. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in H.
    assert (B1 : 0 <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 12 <= AsanEmbed.ASHOFF) by (vm_compute; split; discriminate).
    assert (B2 : 0 <= errno_addr (Z_to_bv 64 RTlsA.RATP_A)
                 /\ errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <= AsanEmbed.ASHOFF) by (vm_compute; split; discriminate).
    lia.
  Qed.

   
  Lemma gzm_shad_out : forall y, 0 <= y -> ~ XT (AsanEmbed.shad y).
  Proof.
    intros y Hy H. pose proof (gzm_xt_low _ H) as B. rewrite Shadow.shad_div in B.
    assert (0 <= y / 8) by (Z.div_mod_to_equations; lia). lia.
  Qed.

   
  Lemma gzm_xt_img : forall a, XT a -> 0 <= a < ABase.AIMG_HI.
  Proof.
    intros a H. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in H.
    assert (B1 : 0 <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 12 <= ABase.AIMG_HI) by (vm_compute; split; discriminate).
    assert (B2 : 0 <= errno_addr (Z_to_bv 64 RTlsA.RATP_A)
                 /\ errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <= ABase.AIMG_HI) by (vm_compute; split; discriminate).
    lia.
  Qed.

   
  Ltac gzm_apart A n :=
    let D1 := fresh "D1" in let D2 := fresh "D2" in
    assert (D1 : (A + n <=? DASImg.PAEF_BLOCK + 8) || (DASImg.PAEF_BLOCK + 12 <=? A) = true) by (vm_compute; reflexivity);
    assert (D2 : (A + n <=? errno_addr (Z_to_bv 64 RTlsA.RATP_A))
                 || (errno_addr (Z_to_bv 64 RTlsA.RATP_A) + 4 <=? A) = true) by (vm_compute; reflexivity);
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
      intro X. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X. gzm_apart DASImg.RAUXV_CELL 8. lia.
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
    - intro X. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X.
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
      intro X. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in X.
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

   
   
   
  Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
  Local Notation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

   
  Lemma gzm_lookup_in : forall (x : N) (bl : list (N * (aptrA * Z))) e,
    ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl).
  Proof.
    intros x bl e. induction bl as [|[b' pq] bl IH]; cbn; [discriminate|].
    destruct (N.eqb_spec b' x) as [->|NE]; [intros _; left; reflexivity| intros H; right; exact (IH H)].
  Qed.

   
  Lemma gzm_id_old : forall (bl : list (N * (aptrA * Z))) (t : Z) (x : N),
    Forall (fun y => Z.of_N (fst y) < t) bl -> In x (map fst bl) -> Z.of_N x < t.
  Proof.
    intros bl t x F I. apply in_map_iff in I. destruct I as (y & <- & Iy).
    rewrite Forall_forall in F. exact (F y Iy).
  Qed.

   
  Lemma gzm_dstate : forall (d : DSA) (BL : list (N * (aptrA * Z))) (e t : Z),
    let d' := DState.sd_alloc_n
                (DState.sd_t (DState.sd_blocks d BL)
                   (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) (DslZlibS.zt_sys (DState.d_t d))) e)) t in
    DState.d_blocks d' = BL /\ DState.d_alloc_n d' = t /\ DState.d_sched32 d' = DState.d_sched32 d
    /\ DState.d_cfg d' = DState.d_cfg d /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
    /\ DslZlibS.zt_errno (DState.d_t d') = e.
  Proof.
    intros d BL e t. destruct d as [].
    repeat match goal with z : DslZlibS.zt |- _ => destruct z end.
    cbn. repeat split; reflexivity.
  Qed.

  Variable RESV : list (Z * Z).
  Variable atraces_okS : ABase.alayout -> Prop.
  Variable D : Z.
  

  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (AMalloc_iface.aci AI)
          /\ fst iv <= DASImg.PAEF_EXT /\ DASImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_errnoA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA)
    /\ GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA) + 4 <= snd iv.
  Lemma gzm_ci : A_tmallocStmt.tmalloc_ciA (AMalloc_iface.aci AI).
  Proof.
    unfold A_tmallocStmt.tmalloc_ciA, A_tmallocStmt.tm_errno. destruct gzc_aci_schedA as (S1 & S2).
    split; [exact S1|]. split; [exact S2|].
    rewrite <- GzCallInstSA.gzc_RATPA_eq. exact gzc_aci_errnoA.
  Qed.
   
  Hypothesis gzm_depth : ABase.AMALLOC_STACK <= D.

  Theorem malloc_spec_of_trampA :
    GzipMallocNativeSpecA.tramp_mallocA AI RESV ->
    GzipMallocSpecA.malloc_spec_sA_stmt (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS
      (fun L => AMalloc_iface.aresv_ok L RESV) RESV D.
  Proof.
    intros TM. unfold GzipMallocSpecA.malloc_spec_sA_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK n lo B A0 NR (tr & UNW) S0 RA1 RA2 CP.
    unfold GzMallocCalleeSA.cpreA, GzCallA.gz_call_preA, GzCallA.gz_dpreA, GzCallA.gz_xpreA in CP.
    destruct CP as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                    (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC & STK & LD).
    pose proof (GzCallInstSA.gzc_errno_cell_lawA _ _ _ _ _ P7) as EC.
    destruct P15 as (FP1 & _ & FP3 & _).
    assert (STK0 : 0 <= ABase.AMALLOC_STACK) by (vm_compute; discriminate).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
    assert (EA0 : Z_to_bv 64 n = a0) by (rewrite <- A0; apply Z_to_bv_bv_unsigned).
    assert (ETP : Z_to_bv 64 RTlsA.RATP_A = tp) by (rewrite X1, GzCallInstSA.gzc_RATPA_eq; reflexivity).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (TM L RNG d st (GzCallA.gz_blocksA LB LBL FK) m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (bv_unsigned sp) lo n tr) as K.
    rewrite ESP, EA0, ETP in K.
    unfold A_tmallocStmt.TMALLOC_STACK_A, A_tmallocStmt.tm_errno in K. rewrite ETP in K.
    specialize (K P1 X14 gzm_ci P10 STK ltac:(lia) ltac:(lia) X2 ltac:(lia) UNW S0 RA1 RA2 (proj1 P11) P8 EC X7
                  ltac:(lia) X10 NR FP1 FP3 P16).
    unfold ImplA.implMDA in *.
    eapply ITreeAU2.implF_epost_mono; [exact K|]. clear K.
    intros [[r d'] st'] RNG' ms' Q0. cbn [fst snd] in *.
    unfold A_tmallocStmt.tramp_malloc_postA in Q0.
    destruct Q0 as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                    & nb & NL & e' & EMS & ED & MT & HA & SO & BLK & AEF & ERR & MI' & ST' & RT' & HP).
    rewrite ESP, ETP in EMS. unfold A_tmallocStmt.tm_errno in ERR. rewrite ETP in ERR.
     
    destruct (gzm_dstate d (nb ++ DState.d_blocks d) e' (DslBytes.m32 (DState.d_alloc_n d + 1)))
      as (DB & DN & DS & DC & DY & DE).
    rewrite <- ED in DB, DN, DS, DC, DY, DE.
    assert (M32 : DslBytes.m32 (DState.d_alloc_n d + 1) = DState.d_alloc_n d + 1).
    { unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32).
      rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
     
    assert (AP : GzCallInstSA.gzc_apresA AI (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp) XT m m') by exact HP.
    assert (ASP : ATOP <= bv_unsigned sp - D) by lia.
    pose proof (gzm_rauxv_keep _ _ m m' B P4 AP P5 ltac:(lia)) as R'.
    pose proof (gzm_sys_keep _ _ m m' _ SC AP) as S'.
    pose proof (gzm_glob_keep _ _ m m' P12 AP) as G'.
    destruct (gzm_stksh_keep _ _ m m' (bv_unsigned sp) D P13 P14 AP ASP ltac:(lia)) as (K3a & K3b).
    assert (APX : GzCallInstSA.gzc_apresA AI (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp)
                    (fun a => False \/ GzCallA.gz_xsysA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
                                         GzCallInstSA.gzc_sys_fpA tp a) m m').
    { apply (GzCallInstSA.gzc_apres_monoA AI _ (bv_unsigned sp) (bv_unsigned sp) XT _ m m' AP (Z.le_refl _)).
      intros a XA. right. unfold GzCallA.gz_xsysA. unfold A_tmallocStmt.tm_XA, A_tmallocStmt.tm_errno in XA.
      rewrite ETP in XA. destruct XA as [XA|XA].
      - right. right. unfold SchedRepSA.sched_fpSA. left. lia.
      - right. left. exact XA. }
    pose proof (@ATOP_range rc) as ATR.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    destruct r as [[b g]|].
    -  
      destruct MT as (EB & EG & EE & p & A & ENB & ENL). subst nb NL. cbn [app] in HA, DB.
      assert (INB : In (ABase.mkABlock (ABase.ABHeap p) A n)
                       (ABase.mkABlock (ABase.ABHeap p) A n :: GzCallA.gz_blocksA LB LBL FK)) by (left; reflexivity).
      destruct (AMalloc_iface.AI_block AI L RNG' _ _ m' p A n HA INB) as (N1 & RG & _ & _ & SHD & _).
      destruct RG as (AB & N0 & ATP' & M16).
      destruct (AMalloc_iface.AI_block_bounds AI L RNG' _ _ m' _ HA INB) as (B1 & _ & _).
      cbn [ABase.ab_addr] in B1.
      assert (IP : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity).
      destruct (BLK _ (or_introl eq_refl)) as ((body & RW) & _ & _).
      cbn [ABase.ab_addr] in RW.
      assert (HA' : GzCallInstSA.gzc_AHEAPA AI L RNG' (ModelA.psa_m st')
                      (GzCallA.gz_blocksA LB ((p, A, n) :: LBL) FK) m').
      { refine (AMalloc_iface.AI_perm AI L RNG' _ _ _ m' _ HA).
        unfold GzCallA.gz_blocksA. rewrite !map_app. cbn [map]. rewrite <- !app_assoc.
        apply Permutation.Permutation_middle. }
      assert (NI : ~ In b (map fst (DState.d_blocks d))).
      { intro I. pose proof (gzm_id_old _ _ _ (proj1 X11) I) as O. rewrite EB in O.
        rewrite Z2N.id in O by lia. lia. }
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', ((p, A, n) :: LBL), A.
      split; [rewrite EMS; reflexivity|].
      split.
      { unfold GzMallocCalleeSA.cpostA, GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
        rewrite DB, DN, DY, DE.
        split; [| split; [exact X4| split]].
        - split; [exact (AFpZone.fpk_of_le L RNG RNG' FPL)|]. split; [exact MI'|]. split; [exact ST'|].
          split; [exact R'|]. split; [exact HA'|].
          split; [cbn [LibBlkMapA.lbl_relA]; split; [reflexivity| split; [reflexivity| exact P2]]|].
          split; [exact APX|]. split; [exact S'|]. split; [exact ERR|]. split; [exact AEF|].
          split; [intros k0 Hk0; left; right; exact Hk0|].
          split; [exact (conj RT' (match proj2 P11 with ex_intro _ cnt0 B0 => ex_intro _ (Z_to_bv 64 0) (gzm_strerr_keep _ _ _ _ _ _ _ _ _ _ m m' cnt0 P1 HA AP B0) end))|]. split; [exact G'|]. split; [exact K3a| exact K3b].
        - cbn [map fst]. constructor; [exact NI| exact P3].
        - unfold GzCallA.gz_ids_okA. split.
          + constructor; [cbn [fst]; rewrite M32, EB, Z2N.id by lia; lia|].
            eapply Forall_impl; [| exact (proj1 X11)]. intros y Hy. cbn beta in Hy |- *. rewrite M32. lia.
          + cbn [map fst]. constructor; [exact NI| exact P3]. }
      split.
      { intros x e HL. left. rewrite DB. cbn [ZHooksD.blk_lookup].
        destruct (N.eqb_spec b x) as [E|NE]; [|exact HL].
        exfalso. apply NI. rewrite E. exact (gzm_lookup_in _ _ _ HL). }
      split.
      { intros x e k0 H1 H2 H3. right. exact (LibBlkMapA.bmapA_In _ _ _ _ H3). }
      unfold GzMallocCalleeSA.malloc_resA.
      split; [exact EB|]. split; [exact EG|]. split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      exists (p, A, n), body. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite ED, EE; reflexivity|]. split; [exact RW|].
      unfold GzStateA.blk_shA. split.
      + apply (ShzHeapA.shz_of_ablock_any psegsA m' A n A n SHD);
          [lia| lia| Z.div_mod_to_equations; lia| lia| lia| lia].
      + assert (Q : ABase.AREQMAX <= 2 ^ 40) by (vm_compute; discriminate).
        pose proof GzCallInstSA.gzc_img_pos as P0.
        unfold amem_rng. destruct AB as [[q1 q2]|[q1 q2]].
        * left. assert (K : ABase.KLS + 8 <= SHB) by (vm_compute; discriminate). lia.
        * right. pose proof (ABase.ablk_lin A (A + n) (or_intror (conj q1 q2))) as (_ & _ & _ & I4).
          match type of q1 with ?k <= _ => assert (K : HIGHMEM_LO <= k) by (vm_compute; discriminate) end. lia.
    -  
      destruct MT as (ENB & ENL & EE). subst nb NL. cbn [app] in HA, DB.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m', LBL, 0.
      split; [rewrite EMS; reflexivity|].
      split.
      { unfold GzMallocCalleeSA.cpostA, GzCallA.gz_call_postA, GzCallA.gz_xpostA, GzCallA.gz_dpostA.
        rewrite DB, DN, DY, DE.
        split; [| split; [exact X4| split]].
        - split; [exact (AFpZone.fpk_of_le L RNG RNG' FPL)|]. split; [exact MI'|]. split; [exact ST'|].
          split; [exact R'|]. split; [exact HA|]. split; [exact P2|].
          split; [exact APX|]. split; [exact S'|]. split; [exact ERR|]. split; [exact AEF|].
          split; [intros k0 Hk0; left; exact Hk0|].
          split; [exact (conj RT' (match proj2 P11 with ex_intro _ cnt0 B0 => ex_intro _ (Z_to_bv 64 0) (gzm_strerr_keep _ _ _ _ _ _ _ _ _ _ m m' cnt0 P1 HA AP B0) end))|]. split; [exact G'|]. split; [exact K3a| exact K3b].
        - exact P3.
        - unfold GzCallA.gz_ids_okA. split; [| exact (proj2 X11)].
          eapply Forall_impl; [| exact (proj1 X11)]. intros y Hy. cbn beta in Hy |- *. rewrite M32. lia. }
      split.
      { intros x e HL. left. rewrite DB. exact HL. }
      split.
      { intros x e k0 H1 H2 H3. exact (LibBlkMapA.bmapA_In _ _ _ _ H3). }
      unfold GzMallocCalleeSA.malloc_resA.
      split; [reflexivity|]. split; [reflexivity|].
      rewrite ED, EE. unfold GzMallocCalleeSA.malloc_tA. destruct d; reflexivity.
  Qed.
End GzMallocCalleePfA.
