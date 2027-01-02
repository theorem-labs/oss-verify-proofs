(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg TrampSysStmtSA RTlsA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Abbreviation gzc_psegsA := DASImg.psegsAS.
Abbreviation gzc_SYS_BA := AddrAS.d_fabsent.
Abbreviation gzc_AHEAPA I := (AMalloc_iface.AHEAP I).
Abbreviation gzc_aclientA I := (AMalloc_iface.aclient_addr (AMalloc_iface.aci I)).
Abbreviation gzc_sys_preA := (TrampSysStmt.sys_pre DASImg.psegsAS AddrAS.d_fabsent).
Abbreviation gzc_errno_preA := (TrampSysStmt.errno_pre DASImg.psegsAS AddrAS.d_fabsent).
Abbreviation gzc_sys_cellsA := TrampSysStmtSA.sys_cells.
Abbreviation gzc_errno_addrA := (fun tp : word => errno_addr tp).
Abbreviation gzc_RATPA := ABase.ATP.
Abbreviation gzc_rt_cellsA :=
  (fun m : word -> option byte =>
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m
     /\ exists cnt : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StrErrorStmtSA.strerror_cellsSA m
          (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) cnt).
Abbreviation gzc_rauxv_okA := RTlsA.rauxv_okA.
Abbreviation gzc_sched_repA := (@SchedRepSA.sched_repSA DslZlibS.zt DslZlibS.zobj).
Abbreviation gzc_sched_fpA := SchedRepSA.sched_fpSA.
Abbreviation gzc_glob_shzA := ArmStmtSA.glob_shzSA.
Abbreviation gzc_sys_fpA :=
  (fun a : Z => TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent).

Section GzCallInstSA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

   
  Definition gzc_apresA (LBs : list ABase.ablock) (sp : Z) (X : Z -> Prop) (m m' : word -> option byte) : Prop :=
    forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a -> ~ X a ->
      m' (wa a) = m (wa a) /\ (wview DASImg.psegsAS m (wa a) <> None -> wview DASImg.psegsAS m' (wa a) <> None).

   
  Lemma gzc_img_below : ABase.AIMG_HI <= ATOP.
  Proof. pose proof (@ATOP_range rc) as R. assert (I : ABase.AIMG_HI <= ATOP_MIN) by (vm_compute; discriminate). lia. Qed.
  Lemma gzc_img_pos : 0 <= ABase.AIMG_HI.
  Proof. vm_compute; discriminate. Qed.
   
  Lemma gzc_shad_below : forall a, a < 2 ^ 47 -> AsanEmbed.shad a < ATOP.
  Proof.
    intros a Ha. pose proof (@ATOP_range rc) as R.
    assert (I : AsanEmbed.ASHOFF + 2 ^ 44 <= ATOP_MIN) by (vm_compute; discriminate).
    rewrite Shadow.shad_div. assert (D : a / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia). lia.
  Qed.

   
  Lemma stk_shadow_below : forall (D lo sp : Z) (i : nat),
    ATOP <= lo -> lo <= sp - D -> sp <= 2 ^ 47 -> (i < nshz (sp - D) D)%nat ->
    0 <= shadow_of (sp - D) + Z.of_nat i < lo /\ shadow_of (sp - D) + Z.of_nat i < 2 ^ 47.
  Proof.
    intros D lo sp i LA LD S47 Hi. pose proof (@ATOP_lo rc) as ALO.
    unfold nshz in Hi. unfold shadow_of, SHB in *.
    rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma gzc_stksh_frameA : GzCallA.GZA_STKSH_FRAME gzc_psegsA.
  Proof.
    unfold GzCallA.GZA_STKSH_FRAME. intros m m' D lo sp SZ SW LA LD S47 [WM CH].
    split.
    - unfold stk_shz0, shz0, u8ro in *. destruct SZ as (H0 & H1 & H).
      split; [exact H0|]. split; [exact H1|].
      intros i Hi. rewrite <- (H i Hi). rewrite repeat_length in Hi.
      destruct (stk_shadow_below D lo sp i LA LD S47 Hi) as [B B47].
      unfold Mem.mrd. rewrite (CH (wa (shadow_of (sp - D) + Z.of_nat i))); [reflexivity|].
      rewrite wa_unsigned by lia. lia.
    - unfold stk_shw, shw in *. destruct SW as (W0 & W1 & W).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply W. exact Hi.
  Qed.

   
  Lemma gzc_sys_pre_lawA : GzCallA.GZA_SYS_PRE gzc_psegsA gzc_sys_preA gzc_sys_cellsA.
  Proof.
    unfold GzCallA.GZA_SYS_PRE. intros D m s sp tp lo H. unfold TrampSysStmt.sys_pre in H.
    destruct H as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)).
  Qed.

  Lemma gzc_errno_cell_lawA : GzCallA.GZA_ERRNO_CELL gzc_psegsA gzc_errno_preA gzc_errno_addrA.
  Proof.
    unfold GzCallA.GZA_ERRNO_CELL. intros D m sp tp errv H. unfold TrampSysStmt.errno_pre in H.
    destruct H as (H1 & _). exact H1.
  Qed.

  Lemma gzc_aheap_below_lawA : GzCallA.GZA_AHEAP_BELOW (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_BELOW. intros L RNG s LBs m b H Hb.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & B2 & B3).
    pose proof gzc_img_pos as I0.
    split; [lia|]. split; [exact B2|exact B3].
  Qed.

  Lemma gzc_aheap_fp_lawA : GzCallA.GZA_AHEAP_FP (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_FP. intros L RNG s LBs m [[p A] n] H Hk.
    change (In (ABase.mkABlock (ABase.ABHeap p) A n) LBs) in Hk.
    destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n H Hk) as (N1 & RG & R1 & R2 & _).
    change (LibBlkMapA.ab3_addr (p, A, n)) with A. change (LibBlkMapA.ab3_size (p, A, n)) with n.
    split; [exact R1|].
    destruct RG as (_ & _ & _ & AL).
    eapply ExecF.rng_sub; [exact R2| |].
    - rewrite Shadow.shad_div. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity. lia.
    - rewrite Shadow.shad_div. unfold shadow_of, nshz, AsanEmbed.shlen.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gzc_apres_stk_lawA : GzCallA.GZA_APRES_STK gzc_psegsA gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_STK, gzc_apresA. intros LBs lo sp X m m' LA HB CHG a Ha HC _.
    destruct CHG as [WM CH].
    pose proof (@ATOP_range rc) as R. pose proof gzc_img_below as IB.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (OUT : ~ (lo <= a < sp)).
    { destruct HC as [HC | [(iv & Hiv & Hr) | [(b & Hb & Hr) | (a' & Ha' & ->)]]].
      - lia.
      - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
      - specialize (HB b Hb). lia.
      - assert (A47 : a' < 2 ^ 47).
        { destruct Ha' as [Q | [(iv & Hiv & Hr) | (cls & A & n & Hin & Hr)]].
          - lia.
          - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
          - specialize (HB _ Hin). cbn in HB. lia. }
        pose proof (gzc_shad_below a' A47). lia. }
    split.
    - apply CH. rewrite wa_unsigned by lia. exact OUT.
    - apply WM.
  Qed.

  Lemma gzc_rt_shbase_lawA : GzCallA.GZA_RT_SHBASE gzc_psegsA gzc_rt_cellsA.
  Proof. unfold GzCallA.GZA_RT_SHBASE. intros m H. destruct H as ((H1 & _) & _). exact H1. Qed.

   
  Lemma gzc_aheap_frameA : GzCallA.GZA_AHEAP_FRAME gzc_psegsA (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_FRAME. intros L RNG s LBs m m' lo sp H LA S47 CHG. destruct CHG as [WM CH].
    refine (AMalloc_iface.AI_frame AI L RNG s LBs m m' [(lo, sp)] H _ WM _).
    - intros x OUT. apply CH. cbn in OUT. lia.
    - constructor; [|constructor]. left. left. cbn [fst snd]. unfold GzCallA.GZA_PAGE in LA. lia.
  Qed.

   
   
  Lemma gzc_chg_magree : forall lo sp m m', GzCallA.gz_stk_chgA gzc_psegsA lo sp m m' ->
    DrvAgree.magree gzc_psegsA (fun a => ~ (lo <= a < sp)) m m'.
  Proof.
    intros lo sp m m' CHG a Ha Pa. destruct CHG as [WM CH].
    split; [apply CH; rewrite wa_unsigned by lia; exact Pa | apply WM].
  Qed.

   
  Lemma gzc_chg_mem_inv : forall lo sp m m', ATOP <= lo -> GzCallA.gz_stk_chgA gzc_psegsA lo sp m m' ->
    mem_inv gzc_psegsA m -> mem_inv gzc_psegsA m'.
  Proof.
    intros lo sp m m' LA CHG MI x b E. destruct CHG as [WM CH].
    pose proof gzc_img_below as IB. unfold ABase.AIMG_HI in IB.
    destruct (Z_lt_le_dec (bv_unsigned x) lo) as [Lx|Lx].
    - rewrite (CH x ltac:(lia)) in E. exact (MI x b E).
    - unfold Mem.ro_addr.
      rewrite (DASImg.ref_find_segment_none (bv_unsigned x) 1 ltac:(lia) ltac:(right; lia)). reflexivity.
  Qed.

  Lemma gzc_sys_frameA : GzCallA.GZA_SYS_FRAME gzc_psegsA gzc_sys_preA.
  Proof.
    unfold GzCallA.GZA_SYS_FRAME. intros D m m' s sp tp lo H LA CHG.
    unfold TrampSysStmt.sys_pre in *. destruct H as (H1 & H2 & H3 & H4 & H5 & H6).
    pose proof (@ATOP_range rc) as R. pose proof gzc_img_below as IB. unfold ABase.AIMG_HI in IB.
    assert (SE : TrampSysStmt.SYS_END AddrAS.d_fabsent <= ATOP_MIN) by (vm_compute; discriminate).
    split; [|split; [|split; [exact H3|split; [exact (gzc_chg_mem_inv lo _ m m' LA CHG H4)|exact (conj H5 H6)]]]].
    - apply (SysCellsP.sys_cells_magree _ _ _ m m' s (gzc_chg_magree lo _ m m' CHG)); [|exact H1].
      intros a Ha. lia.
    - destruct CHG as [WM CH]. destruct H2 as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|].
      intros a Ha. destruct (S2 a Ha) as (WV & _). pose proof (WM _ WV) as WV'. split; [exact WV'|].
      destruct (m' (wa a)) as [b|] eqn:E.
      + exists b. unfold Mem.mrd. rewrite E. reflexivity.
      + exfalso. apply WV'. unfold wview. rewrite E. rewrite wa_unsigned by lia.
        rewrite (DASImg.ref_find_segment_none a 1 ltac:(lia) ltac:(right; lia)). reflexivity.
  Qed.

  Lemma gzc_errno_frameA : GzCallA.GZA_ERRNO_FRAME gzc_psegsA gzc_errno_preA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_ERRNO_FRAME. intros D m m' sp tp errv lo H TP LA CHG. subst tp.
    unfold TrampSysStmt.errno_pre in *. destruct H as (H1 & H2 & H3).
    split; [|exact (conj H2 H3)].
    pose proof (@ATOP_range rc) as R.
    assert (TU : bv_unsigned (Z_to_bv 64 ABase.ATP) + (-164) + 4 <= ATOP_MIN) by (vm_compute; discriminate).
    remember (bv_unsigned (Z_to_bv 64 ABase.ATP)) as E eqn:HE. clear HE.
    refine (DrvAgree.rw_cells_magree _ _ m m' _ _ (gzc_chg_magree lo _ m m' CHG) H1 _).
    intros a Ha. cbn in Ha. lia.
  Qed.

  Lemma gzc_rt_frameA : GzCallA.GZA_RT_FRAME gzc_psegsA gzc_rt_cellsA.
  Proof.
    unfold GzCallA.GZA_RT_FRAME. intros m m' lo sp H LA CHG.
    pose proof (@ATOP_range rc) as R.
    pose proof (gzc_chg_magree lo sp m m' CHG) as MG.
    assert (AO : MemRel.agree_out [(lo, sp - lo)] m m').
    { destruct CHG as [_ CH]. intros x NI. apply CH. cbn in NI. lia. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
                  match type of Ha with _ <= _ < ?B =>
                    let HB := fresh "HB" in assert (HB : B <= ATOP_MIN) by (vm_compute; discriminate); cbv beta; lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in let NI := fresh "NI" in intros x Hx NI;
              match type of Hx with _ <= _ < ?B =>
                let HB := fresh "HB" in assert (HB : B <= ATOP_MIN) by (vm_compute; discriminate);
                cbn in NI; lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            match type of Ha with _ <= _ < ?B =>
              let HB := fresh "HB" in assert (HB : B <= ATOP_MIN) by (vm_compute; discriminate); cbv beta; lia end).
  Qed.

   
  Lemma gzc_rauxv_frameA : GzCallA.GZA_RAUXV_FRAME gzc_psegsA gzc_rauxv_okA.
  Proof.
    unfold GzCallA.GZA_RAUXV_FRAME. intros m m' B lo sp H LA SB CHG.
    pose proof (@ATOP_range rc) as R. pose proof (gzc_chg_magree lo sp m m' CHG) as MG.
    unfold RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha.
      match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= ATOP_MIN) by (vm_compute; discriminate) end. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. lia.
  Qed.

   
  Lemma gzc_locale_frameA : GzCallA.GZA_LOCALE_FRAME gzc_psegsA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_LOCALE_FRAME. intros m m' lo sp H LA CHG.
    pose proof (@ATOP_range rc) as R. pose proof gzc_img_below as IB. unfold ABase.AIMG_HI in IB.
    unfold GzLocaleP.LOCALE_OK in *. destruct H as (T & L & c & H1 & H2 & H3).
    assert (TU : bv_unsigned (Z_to_bv 64 ABase.ATP) - 48 + 8 <= ATOP_MIN) by (vm_compute; discriminate).
    remember (bv_unsigned (Z_to_bv 64 ABase.ATP)) as E eqn:HE. clear HE.
    split; [exact T|]. exists L, c.
    destruct CHG as [WM CH].
    assert (MU : Frame.munch [(lo, sp)] m m').
    { intros x OUT. apply CH. cbn in OUT. lia. }
    split; [|split; [|exact H3]].
    - refine (Frame.ro_cells_transport _ [(lo, sp)] m m' _ _ H1 MU _). cbn. lia.
    - assert (L7 : bv_unsigned L + 40 + 7 < AddrAS.img_hi).
      { destruct (Z_lt_le_dec (bv_unsigned L + 40 + 7) AddrAS.img_hi) as [Q|Q]; [exact Q|]. exfalso.
        pose proof H2 as H2'. destruct H2' as [WF (B0 & B1 & _)].
        rewrite (cells_bytes_length _ WF) in B1. cbn in B1.
        apply (H3 7 ltac:(lia)). apply DASImg.ref_seg_rom_none. right.
        rewrite Mem.wa_unsigned by lia. exact Q. }
      refine (Frame.ro_cells_transport _ [(lo, sp)] m m' _ _ H2 MU _). cbn. lia.
  Qed.

   
  Lemma gzc_sched_frameA : GzCallA.GZA_SCHED_FRAME gzc_psegsA gzc_sched_repA.
  Proof.
    unfold GzCallA.GZA_SCHED_FRAME. intros m m' d lo sp H LA CHG.
    pose proof (@ATOP_range rc) as R.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzc_chg_magree lo sp m m' CHG) _ H).
    intros a Ha. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= ATOP_MIN) by (vm_compute; discriminate) end; lia).
  Qed.

   
  Lemma gzc_RATPA_eq : gzc_RATPA = RTlsA.RATP_A.
  Proof. reflexivity. Qed.

   
   
  Definition gzc_safeA (sp a : Z) : Prop :=
    a < ABase.AIMG_HI \/ (ATOP <= a /\ sp <= a) \/ (exists y, 0 <= y < 2 ^ 47 /\ a = AsanEmbed.shad y).

  Lemma gzc_wr_outside : forall L RNG s LBs m lo sp W,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> ATOP + GzCallA.GZA_PAGE <= lo ->
    GzCallA.gz_wr_okA LBs lo sp W -> forall a, gzc_safeA sp a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros L RNG s LBs m lo sp W H LA WR a SA. pose proof gzc_img_below as IB.
    unfold GzCallA.GZA_PAGE in LA. unfold GzCallA.gz_wr_okA in WR.
    induction WR as [|iv W' OK WR' IH]; [exact I|]. destruct iv as [l h]. cbn [fst snd] in OK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [|exact IH].
    destruct OK as [[O1 O2] | (k & Hk & O1 & O2)].
    - destruct SA as [SA | [SA | (y & Hy & ->)]]; [lia | lia |]. pose proof (gzc_shad_below y ltac:(lia)). lia.
    - destruct k as [[p A] n].
      change (In (ABase.mkABlock (ABase.ABHeap p) A n) LBs) in Hk.
      change (LibBlkMapA.ab3_addr (p, A, n)) with A in O1, O2.
      change (LibBlkMapA.ab3_size (p, A, n)) with n in O2.
      destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m _ H Hk) as (B1 & B2 & B3). cbn in B1, B2, B3.
      destruct SA as [SA | [SA | (y & Hy & ->)]]; [lia | lia |].
      destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n H Hk) as (_ & RG & _). destruct RG as (AB & _).
      pose proof (ABase.shad_in_band y Hy) as SB.
      pose proof (ABase.ablk_clear_band A (A + n) (AsanEmbed.shad y) AB ltac:(lia)) as NB. lia.
  Qed.

  Lemma gzc_wr_magree : forall L RNG s LBs m m' lo sp W,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> ATOP + GzCallA.GZA_PAGE <= lo -> GzCallA.gz_wr_okA LBs lo sp W ->
    Frame.munch W m m' -> Frame.wmono gzc_psegsA m m' ->
    DrvAgree.magree gzc_psegsA (gzc_safeA sp) m m'.
  Proof.
    intros L RNG s LBs m m' lo sp W H LA WR MU WM a Ha SA.
    exact (DrvAgree.magree_of_munch _ W m m' MU WM a Ha (gzc_wr_outside L RNG s LBs m lo sp W H LA WR a SA)).
  Qed.

   
  Definition gzc_fr (W : list (Z * Z)) : MemRel.franges := map (fun iv => (fst iv, snd iv - fst iv)) W.
  Lemma gzc_fr_outside : forall W x, ~ MemRel.in_franges (gzc_fr W) x -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x.
  Proof.
    induction W as [|[l h] W IH]; intros x H; [exact I|]. cbn in H. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside].
    assert (N1 : ~ (l <= x < l + (h - l))) by tauto.
    assert (N2 : ~ MemRel.in_franges (gzc_fr W) x) by tauto.
    split; [lia | exact (IH x N2)].
  Qed.
  Lemma gzc_outside_fr : forall W x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W x -> ~ MemRel.in_franges (gzc_fr W) x.
  Proof.
    induction W as [|[l h] W IH]; intros x H; [exact (fun F => F)|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in H. cbn.
    destruct H as [H1 H2]. intros [F|F]; [lia | exact (IH x H2 F)].
  Qed.

  Lemma gzc_aheap_wrA : GzCallA.GZA_AHEAP_WR gzc_psegsA (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_WR. intros L RNG s LBs m m' lo sp W H LA S47 MU WM WR.
    refine (AMalloc_iface.AI_frame AI L RNG s LBs m m' W H MU WM _).
    unfold GzCallA.gz_wr_okA in WR. unfold GzCallA.GZA_PAGE in LA.
    eapply Forall_impl; [|exact WR]. intros [l h] OK. cbn [fst snd] in *.
    destruct OK as [[O1 O2] | (k & Hk & O1 & O2)].
    - left. left. lia.
    - right. left. exists (GzCallA.to_ablockS k). split; [exact Hk|].
      destruct k as [[p A] n].
      change (LibBlkMapA.ab3_addr (p, A, n)) with A in O1, O2.
      change (LibBlkMapA.ab3_size (p, A, n)) with n in O2.
      unfold GzCallA.to_ablockS. cbn [fst snd ABase.ab_addr ABase.ab_size]. lia.
  Qed.

  Lemma gzc_rauxv_wrA : GzCallA.GZA_RAUXV_WR gzc_psegsA (gzc_AHEAPA AI) gzc_rauxv_okA.
  Proof.
    unfold GzCallA.GZA_RAUXV_WR. intros L RNG s LBs m m' lo sp W B H HH LA S47 SB MU WM WR.
    pose proof (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha. left.
      match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate) end. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. right. left. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. right. left. lia.
  Qed.

  Lemma gzc_sched_wrA : GzCallA.GZA_SCHED_WR gzc_psegsA (gzc_AHEAPA AI) gzc_sched_repA.
  Proof.
    unfold GzCallA.GZA_SCHED_WR. intros L RNG s LBs m m' lo sp W d H HH LA S47 MU WM WR.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate) end; lia).
  Qed.

  Lemma gzc_sys_wrA : GzCallA.GZA_SYS_WR gzc_psegsA (gzc_AHEAPA AI) gzc_sys_cellsA.
  Proof.
    unfold GzCallA.GZA_SYS_WR. intros L RNG s LBs m m' lo sp W z H HH LA S47 MU WM WR.
    assert (SE : TrampSysStmt.SYS_END AddrAS.d_fabsent <= ABase.AIMG_HI) by (vm_compute; discriminate).
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. lia.
  Qed.

  Lemma gzc_errno_wrA : GzCallA.GZA_ERRNO_WR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_ERRNO_WR. intros L RNG s LBs m m' lo sp W tp errv H HH LA S47 TP MU WM WR. subst tp.
    assert (TU : bv_unsigned (Z_to_bv 64 ABase.ATP) + (-164) + 4 <= ABase.AIMG_HI) by (vm_compute; discriminate).
    cbv beta in *.
    remember (bv_unsigned (Z_to_bv 64 ABase.ATP)) as E eqn:HE. clear HE.
    refine (DrvAgree.rw_cells_magree _ _ m m' _ _ (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) H _).
    intros a Ha. left. cbn in Ha. lia.
  Qed.

  Lemma gzc_rt_wrA : GzCallA.GZA_RT_WR gzc_psegsA (gzc_AHEAPA AI) gzc_rt_cellsA.
  Proof.
    unfold GzCallA.GZA_RT_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (gzc_wr_outside L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (gzc_fr W) m m').
    { intros x NI. apply MU. apply gzc_fr_outside. exact NI. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; left;
                  match type of Ha with _ <= _ < ?Bd =>
                    let HB := fresh "HB" in assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply gzc_outside_fr; apply OUT; left;
              match type of Hx with _ <= _ < ?Bd =>
                let HB := fresh "HB" in assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate); lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            left; match type of Ha with _ <= _ < ?Bd =>
              let HB := fresh "HB" in assert (HB : Bd <= ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
  Qed.

  Lemma gzc_stksh_wrA : GzCallA.GZA_STKSH_WR gzc_psegsA (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_STKSH_WR. intros L RNG s LBs m m' lo sp W D SZ SW HH LA S47 LD MU WM WR.
    pose proof (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (@ATOP_lo rc) as ALO. unfold GzCallA.GZA_PAGE in LA.
    split.
    - unfold stk_shz0, shz0, u8ro in *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha. right. right.
      rewrite repeat_length in Ha.
      exists (8 * (a - AsanEmbed.ASHOFF)). split; [|symmetry; apply AMalloc_iface.shad_unshad].
      assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity.
      unfold nshz, shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      Z.div_mod_to_equations. lia.
    - unfold stk_shw, shw in *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply Wr. exact Hi.
  Qed.

  Lemma gzc_locale_wrA : GzCallA.GZA_LOCALE_WR gzc_psegsA (gzc_AHEAPA AI) gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_LOCALE_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold GzLocaleP.LOCALE_OK in *. destruct H as (T & Lc & c & H1 & H2 & H3).
    assert (TU : bv_unsigned (Z_to_bv 64 ABase.ATP) - 48 + 8 <= ABase.AIMG_HI) by (vm_compute; discriminate).
    remember (bv_unsigned (Z_to_bv 64 ABase.ATP)) as E eqn:HE. clear HE.
    split; [exact T|]. exists Lc, c.
    split; [|split; [|exact H3]].
    - destruct H1 as [WF BA]. split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
    - pose proof H2 as H2'. destruct H2' as [WF BA]. pose proof BA as (B0 & B1 & _).
      rewrite (cells_bytes_length _ WF) in B1. cbn in B1.
      assert (L7 : bv_unsigned Lc + 40 + 7 < AddrAS.img_hi).
      { destruct (Z_lt_le_dec (bv_unsigned Lc + 40 + 7) AddrAS.img_hi) as [Q|Q]; [exact Q|]. exfalso.
        apply (H3 7 ltac:(lia)). apply DASImg.ref_seg_rom_none. right.
        rewrite Mem.wa_unsigned by lia. exact Q. }
      split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. unfold ABase.AIMG_HI. lia.
  Qed.

   
  Lemma gzc_client_off_stack : forall LBs lo sp a,
    ATOP <= lo -> (forall b, In b LBs -> ABase.ab_addr b + ABase.ab_size b <= ATOP) ->
    AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a -> ~ (lo <= a < sp).
  Proof.
    intros LBs lo sp a LA HB HC.
    pose proof (@ATOP_range rc) as R. pose proof gzc_img_below as IB.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    destruct HC as [HC | [(iv & Hiv & Hr) | [(b & Hb & Hr) | (a' & Ha' & ->)]]].
    - lia.
    - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
    - specialize (HB b Hb). lia.
    - assert (A47 : a' < 2 ^ 47).
      { destruct Ha' as [Q | [(iv & Hiv & Hr) | (cls & A & n & Hin & Hr)]].
        - lia.
        - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
        - specialize (HB _ Hin). cbn in HB. lia. }
      pose proof (gzc_shad_below a' A47). lia.
  Qed.

  Lemma gzc_apres_wrA : forall LBs lo sp (X : Z -> Prop) W m m',
    ATOP <= lo -> (forall b, In b LBs -> ABase.ab_addr b + ABase.ab_size b <= ATOP) ->
    Frame.munch W m m' -> Frame.wmono gzc_psegsA m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W ->
    gzc_apresA LBs sp X m m'.
  Proof.
    intros LBs lo sp X W m m' LA HB MU WM FW a Ha HC NX.
    pose proof (gzc_client_off_stack LBs lo sp a LA HB HC) as OS.
    split; [|apply WM]. apply MU. rewrite wa_unsigned by lia. clear MU.
    induction FW as [|iv W' OK FW' IH]; [exact I|]. destruct iv as [l h]. cbn [fst snd] in OK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [|exact IH].
    destruct OK as [[O1 O2]|OX]; [lia|].
    intro R. apply NX. apply OX. exact R.
  Qed.

  

  Lemma gzc_glob_frameA : GzCallA.GZA_GLOB_FRAME gzc_psegsA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_GLOB_FRAME. intros m m' lo sp G LA CHG.
    refine (GlobShzTopSA.glob_shzSA_magree (fun a => ~ (lo <= a < sp)) m m' (gzc_chg_magree lo sp m m' CHG) _ G).
    intros a (y & Hy & E). subst a. pose proof (gzc_shad_below y ltac:(lia)) as SB. lia.
  Qed.
  Lemma gzc_glob_wrA : GzCallA.GZA_GLOB_WR gzc_psegsA (gzc_AHEAPA AI) gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_GLOB_WR. intros L RNG s LBs m m' lo sp W G HH LA S47 MU WM WR.
    exact (GlobShzTopSA.glob_shzSA_magree (gzc_safeA sp) m m'
             (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) (fun a H => or_intror (or_intror H)) G).
  Qed.

   
  Lemma gzc_pre_frameA : forall atr ares,
    GzCallA.GZA_PRE_FRAME gzc_psegsA AddrAS.img_lo AddrAS.img_hi (gzc_AHEAPA AI) gzc_sched_repA gzc_rauxv_okA
      gzc_sys_preA gzc_errno_preA gzc_errno_addrA gzc_RATPA gzc_rt_cellsA gzc_glob_shzA atr ares.
  Proof.
    intros atr ares.
    apply GzCallA.gz_call_preA_frame;
      [ exact gzc_aheap_frameA | exact gzc_rauxv_frameA | exact gzc_sched_frameA | exact gzc_sys_frameA
      | exact gzc_errno_frameA | exact gzc_rt_frameA | exact gzc_glob_frameA | exact gzc_stksh_frameA
      | exact gzc_locale_frameA ].
  Qed.

   
  Lemma gzc_errno_placeA :
    AddrAS.img_lo <= gzc_errno_addrA (Z_to_bv 64 gzc_RATPA)
    /\ gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <= AddrAS.img_hi
    /\ gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) mod 4 = 0.
  Proof. vm_compute. split; [discriminate|split; [discriminate|reflexivity]]. Qed.

  

  Lemma gzc_errno_shz_ofA : forall m : word -> option byte,
    shz0 gzc_psegsA m RTlsA.RERRNO_A 4 -> shz gzc_psegsA m (gzc_errno_addrA (Z_to_bv 64 gzc_RATPA)) 4.
  Proof.
    intros m H.
    assert (E : gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) = RTlsA.RERRNO_A) by (vm_compute; reflexivity).
    cbv beta. rewrite E. apply shz0_shz; [vm_compute; discriminate | lia | exact H].
  Qed.

   
  Lemma gzc_errno_shzA : GzCallA.GZA_ERRNO_SHZ gzc_psegsA gzc_errno_addrA gzc_RATPA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_ERRNO_SHZ. intros m G.
    destruct (GlobShzTopSA.gs_spineTopSA m G) as [ST _]. unfold ArmStmtSA.glob_stat_shzSA in ST.
    destruct ST as (_ & _ & _ & _ & _ & _ & _ & _ & _ & E & _).
    exact (gzc_errno_shz_ofA m E).
  Qed.

   
   
  Lemma gzc_apres_magree : forall LBs sp m m',
    gzc_apresA LBs sp (fun _ => False) m m' ->
    DrvAgree.magree gzc_psegsA (AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp) m m'.
  Proof. intros LBs sp m m' H a Ha Ca. exact (H a Ha Ca (fun F => F)). Qed.

   
  Lemma gzc_apres_of_presA : forall LBs sp (X : Z -> Prop) m m',
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> gzc_apresA LBs sp X m m'.
  Proof. intros LBs sp X m m' H a Ha Ca _. exact (H a Ha Ca). Qed.

  Lemma gzc_apres_transA : GzCallA.GZA_APRES_TRANS gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_TRANS, gzc_apresA. intros LBs sp X m1 m2 m3 H1 H2 a Ha Ca NX.
    destruct (H1 a Ha Ca NX) as [E1 W1]. destruct (H2 a Ha Ca NX) as [E2 W2].
    split; [rewrite E2; exact E1 | intro V; exact (W2 (W1 V))].
  Qed.

  Lemma gzc_apres_monoA : GzCallA.GZA_APRES_MONO gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_MONO, gzc_apresA. intros LBs sp sp' X X' m m' H LE XX a Ha Ca NX.
    apply (H a Ha).
    - destruct Ca as [C|[C|[C|C]]];
        [left; lia | right; left; exact C | right; right; left; exact C | right; right; right; exact C].
    - intro Xa. exact (NX (XX a Xa)).
  Qed.

   
  Lemma gzc_hb_ids_in : forall (LB : list ABase.ablock) p A n,
    In (ABase.mkABlock (ABase.ABHeap p) A n) LB -> In p (ABase.hb_ids LB).
  Proof.
    intros LB p A n H. unfold ABase.hb_ids. apply in_flat_map.
    exists (ABase.mkABlock (ABase.ABHeap p) A n). split; [exact H | cbn; left; reflexivity].
  Qed.

  Lemma gzc_hb_unique : forall (LB : list ABase.ablock) p A n A' n',
    List.NoDup (ABase.hb_ids LB) ->
    In (ABase.mkABlock (ABase.ABHeap p) A n) LB -> In (ABase.mkABlock (ABase.ABHeap p) A' n') LB ->
    A' = A /\ n' = n.
  Proof.
    induction LB as [|b LB IH]; intros p A n A' n' ND H1 H2; [destruct H1|].
    unfold ABase.hb_ids in ND. cbn [flat_map] in ND.
    destruct H1 as [H1|H1]; destruct H2 as [H2|H2].
    - split; congruence.
    - subst b. cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
      exfalso. apply NI. exact (gzc_hb_ids_in LB p A' n' H2).
    - subst b. cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
      exfalso. apply NI. exact (gzc_hb_ids_in LB p A n H1).
    - apply (IH p A n A' n'); [|exact H1|exact H2]. apply NoDup_app_remove_l in ND. exact ND.
  Qed.

  Lemma gzc_abkind_eqb_true : forall k k', ABase.abkind_eqb k k' = true -> k = k'.
  Proof.
    intros [p|c] [p'|c'] E; cbn in E; try discriminate.
    - apply N.eqb_eq in E. subst p'. reflexivity.
    - apply Z.eqb_eq in E. subst c'. reflexivity.
  Qed.

  Lemma gzc_lb_remove_in : forall (LB : list ABase.ablock) pid b,
    In b LB -> ABase.ab_kind b <> ABase.ABHeap pid -> In b (ABase.lb_remove pid LB).
  Proof.
    intros LB pid b Hb NK. unfold ABase.lb_remove. revert Hb.
    induction LB as [|c LB IH]; intro Hb; [destruct Hb|].
    cbn. destruct (ABase.abkind_eqb (ABase.ab_kind c) (ABase.ABHeap pid)) eqn:E; cbn.
    - destruct Hb as [Hb|Hb]; [subst c; exfalso; apply NK; exact (gzc_abkind_eqb_true _ _ E) | exact (IH Hb)].
    - destruct Hb as [Hb|Hb]; [left; exact Hb | right; exact (IH Hb)].
  Qed.

  Lemma gzc_apres_dropA : GzCallA.GZA_APRES_DROP (gzc_AHEAPA AI) gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_DROP, gzc_apresA.
    intros L RNG s LBs m0 pid A n sp X m m' HH Hin HX H a Ha Ca NX.
    change (In (ABase.mkABlock (ABase.ABHeap pid) A n) LBs) in Hin.
    pose proof (AMalloc_iface.AI_hb_ids AI L RNG s LBs m0 HH) as ND.
    apply (H a Ha); [|exact NX].
    destruct Ca as [C|[C|[(b & Hb & Hr)|(a' & Ha' & E)]]].
    - left. exact C.
    - right. left. exact C.
    - right. right. left. exists b. split; [|exact Hr].
      apply gzc_lb_remove_in; [exact Hb|]. intro K.
      destruct b as [k bA bn]. cbn in K, Hr. subst k.
      destruct (gzc_hb_unique LBs pid A n bA bn ND Hin Hb) as [EA En]. subst bA bn.
      apply NX. apply HX. exact Hr.
    - right. right. right. exists a'. split; [|exact E].
      destruct Ha' as [Q|[Q|(c & FA & fn & Hf & Hr)]]; [left; exact Q | right; left; exact Q | right; right].
      exists c, FA, fn. split; [|exact Hr].
      apply gzc_lb_remove_in; [exact Hf | cbn; discriminate].
  Qed.

   
  Lemma gzc_shadow_of_shad : forall y, shadow_of y = AsanEmbed.shad y.
  Proof.
    intro y. rewrite Shadow.shad_div. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity. lia.
  Qed.

  

  Lemma gzc_fk_win_out : forall L RNG s LBs m lo sp l h a,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> ATOP + GzCallA.GZA_PAGE <= lo -> lo <= sp ->
    ((lo <= l /\ h <= sp)
     \/ (ABase.al_fake L <= l /\ h <= ABase.al_fake L + AFake_iface.FAKESZ)
     \/ (shadow_of (ABase.al_fake L) <= l /\ h <= shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8)) ->
    (sp <= a \/ 0 <= a < ABase.AIMG_HI
     \/ (exists a', ATOP <= a' < 2 ^ 47 /\ a = AsanEmbed.shad a')
     \/ (exists a', 0 <= a' < ABase.AIMG_HI /\ a = AsanEmbed.shad a')) ->
    ~ (l <= a < h).
  Proof.
    intros L RNG s LBs m lo sp l h a HH LA LS OK SA.
    pose proof (@ATOP_range rc) as R. pose proof (@ATOP_lo rc) as ALO.
    pose proof gzc_img_below as IB. pose proof gzc_img_pos as I0.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (I44 : AsanEmbed.ASHOFF + 2 ^ 44 <= ATOP_MIN) by (vm_compute; discriminate).
    assert (IS : ABase.AIMG_HI <= AsanEmbed.ASHOFF) by (vm_compute; discriminate).
    assert (I8 : ABase.AIMG_HI mod 8 = 0) by (vm_compute; reflexivity).
    destruct (AMalloc_iface.AI_layout AI L RNG s LBs m HH) as (_ & _ & _ & _ & _ & _ & F1 & F2).
    pose proof (AMalloc_iface.AI_fakez AI L RNG s LBs m HH) as FZ. unfold ABase.sclr in FZ.
    unfold GzCallA.GZA_PAGE in LA. unfold AFake_iface.FAKESZ in OK.
    rewrite !gzc_shadow_of_shad in OK. rewrite !Shadow.shad_div in OK.
    destruct SA as [SA|[SA|[(a' & Ha' & E)|(a' & Ha' & E)]]].
    - destruct OK as [O|[O|O]]; Z.div_mod_to_equations; lia.
    - destruct OK as [O|[O|O]]; Z.div_mod_to_equations; lia.
    - subst a. pose proof (ABase.shad_in_band a' ltac:(lia)) as SB.
      rewrite Shadow.shad_div in SB |- *.
      destruct OK as [O|[O|O]]; Z.div_mod_to_equations; lia.
    - subst a. pose proof (ABase.shad_in_band a' ltac:(lia)) as SB.
      rewrite Shadow.shad_div in SB |- *.
      destruct OK as [O|[O|O]]; Z.div_mod_to_equations; lia.
  Qed.

  Lemma gzc_apres_fkA : GzCallA.GZA_APRES_FK gzc_psegsA (gzc_AHEAPA AI) gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_FK, gzc_apresA.
    intros L RNG s LBs lo sp X m m' W HH LA LS S47 MU WM FW KEEP a Ha Ca _.
    split; [|apply WM].
    pose proof gzc_img_below as IB. pose proof (@ATOP_range rc) as R.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (OUT : (sp <= a \/ 0 <= a < ABase.AIMG_HI
                   \/ (exists a', ATOP <= a' < 2 ^ 47 /\ a = AsanEmbed.shad a')
                   \/ (exists a', 0 <= a' < ABase.AIMG_HI /\ a = AsanEmbed.shad a')) ->
                  m' (wa a) = m (wa a)).
    { intro SAFE. apply MU. rewrite wa_unsigned by lia. clear MU KEEP.
      induction FW as [|iv W' OK FW' IH]; [exact I|]. destruct iv as [l h]. cbn [fst snd] in OK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [|exact IH].
      exact (gzc_fk_win_out L RNG s LBs m lo sp l h a HH LA LS OK SAFE). }
    destruct Ca as [C|[(iv & Hiv & Hr)|[C|(a' & Ha' & E)]]].
    - apply OUT. left. lia.
    - apply OUT. right. left.
      pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
    - exact (KEEP a Ha (or_introl C)).
    - destruct Ha' as [Q|[(iv & Hiv & Hr)|Q]].
      + apply OUT. right. right. left. exists a'. split; [exact Q|exact E].
      + apply OUT. right. right. right. exists a'. split; [|exact E].
        pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv). lia.
      + apply (KEEP a Ha). right. exists a'. split; [exact Q|].
        rewrite gzc_shadow_of_shad. exact E.
  Qed.

   
  Lemma gzc_stksh_keepA : GzCallA.GZA_STKSH_KEEP gzc_psegsA gzc_apresA.
  Proof.
    unfold GzCallA.GZA_STKSH_KEEP. intros LBs sp m m' sp' D SZ SW AP LD S47.
    pose proof (gzc_apres_magree LBs sp m m' AP) as MG.
    pose proof (@ATOP_lo rc) as ALO.
    assert (CL : forall a, shadow_of (sp' - D) <= a < shadow_of (sp' - D) + Z.of_nat (nshz (sp' - D) D) ->
                 AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a).
    { intros a Ha. right. right. right.
      assert (E : AsanEmbed.ASHOFF = SHB) by reflexivity.
      unfold nshz, shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      exists (Z.max (sp' - D) (8 * (a - AsanEmbed.ASHOFF))). split.
      - left. Z.div_mod_to_equations. lia.
      - rewrite Shadow.shad_div. Z.div_mod_to_equations. lia. }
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

  

  Hypothesis gzc_aci_rauxvA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= DASImg.RAUXV_CELL /\ DASImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (AMalloc_iface.aci AI)
          /\ fst iv <= DASImg.PAEF_EXT /\ DASImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_sysA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.
  Hypothesis gzc_aci_errnoA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) /\ gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <= snd iv.
  

  Hypothesis gzc_aci_strerrA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE + 8 <= snd iv.
   
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP + 16) [C4 (Z_to_bv 64 0)].
   
  Hypothesis gzc_glob_keepH : forall m m' : word -> option byte, gzc_glob_shzA m ->
    (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview gzc_psegsA m (wa (shadow_of a)) <> None -> wview gzc_psegsA m' (wa (shadow_of a)) <> None)) ->
    gzc_glob_shzA m'.

  Lemma gzc_aci_client : forall LBs sp A n a,
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= A /\ A + n <= snd iv) -> A <= a < A + n ->
    AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a.
  Proof.
    intros LBs sp A n a (iv & Hiv & H1 & H2) Ha. right. left. unfold ABase.in_ranges.
    exists iv. split; [exact Hiv | lia].
  Qed.

  

  Lemma gzc_rt_heapA : GzCallA.GZA_RT_HEAP (gzc_AHEAPA AI) gzc_apresA gzc_rt_cellsA.
  Proof.
    unfold GzCallA.GZA_RT_HEAP. intros L L' RNG RNG' s s' LBs LBs' LBc sp m m' H H' AP R.
    destruct R as (R & cnt & B). split; [exact (RtCellsHeapA.rt_cellsA_heap AI L RNG s LBs m L' RNG' s' LBs' m' H H' R)|].
    exists (Z_to_bv 64 0). pose proof (gzc_apres_magree LBc sp m m' AP) as MG.
    unfold StrErrorStmtSA.strerror_cellsSA in B |- *. destruct B as (B1 & B2 & _ & _).
    refine (conj _ (conj _ (conj _ _))).
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG B1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 AddrAS.f_strerror)])) with 8 in Ha.
      exact (gzc_aci_client LBc sp _ 8 a gzc_aci_strerrA Ha).
    - pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ H) as RR.
      pose proof (AMalloc_iface.AI_relro AI _ _ _ _ _ H') as RR'.
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI in RR, RR'.
      eapply RtCellsHeapA.rw_cells_keep; [exact B2|]. intros x Hx. cbn in Hx.
      apply RtCellsHeapA.rd_keep_none; [apply RR| apply RR']; lia.
    - assert (EK : StrErrorStmtSA.lsan_cnt (Z_to_bv 64 ABase.ATP) = ABase.ATP + 16) by (vm_compute; reflexivity).
      rewrite EK. exact (gzc_aheap_tp16A _ _ _ _ _ H').
    - vm_compute; reflexivity.
  Qed.

  Lemma gzc_rauxv_keepA : GzCallA.GZA_RAUXV_KEEP gzc_apresA gzc_rauxv_okA.
  Proof.
    unfold GzCallA.GZA_RAUXV_KEEP. intros LBs sp m m' B H AP SB.
    pose proof (gzc_apres_magree LBs sp m m' AP) as MG.
    unfold RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 av)])) with 8 in Ha.
      exact (gzc_aci_client LBs sp DASImg.RAUXV_CELL 8 a gzc_aci_rauxvA Ha).
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. left.
      rewrite u64s_length in Ha. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. left.
      rewrite Mem.length_le8 in Ha. lia.
  Qed.

  Lemma gzc_sched_keepA : GzCallA.GZA_SCHED_KEEP gzc_apresA gzc_sched_repA.
  Proof.
    unfold GzCallA.GZA_SCHED_KEEP. intros LBs sp m m' d H AP.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzc_apres_magree LBs sp m m' AP) _ H).
    intros a Ha. unfold SchedRepSA.sched_fpSA in Ha. pose proof gzc_aci_schedA as [S1 S2].
    destruct Ha as [Ha|Ha].
    - exact (gzc_aci_client LBs sp DASImg.PAEF_BLOCK 24 a S1 Ha).
    - exact (gzc_aci_client LBs sp DASImg.PAEF_EXT 4096 a S2 Ha).
  Qed.

  Lemma gzc_sys_keepA : GzCallA.GZA_SYS_KEEP gzc_apresA gzc_sys_cellsA.
  Proof.
    unfold GzCallA.GZA_SYS_KEEP. intros LBs sp m m' z H AP.
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzc_apres_magree LBs sp m m' AP) _ H).
    intros a Ha. pose proof gzc_aci_sysA as (iv & Hiv & H1 & H2).
    right. left. unfold ABase.in_ranges. exists iv. split; [exact Hiv | lia].
  Qed.

  Lemma gzc_errno_keepA : GzCallA.GZA_ERRNO_KEEP gzc_psegsA gzc_apresA gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_ERRNO_KEEP. intros LBs sp m m' tp errv H AP TP. subst tp.
    refine (DrvAgree.rw_cells_magree _ _ m m' _ _ (gzc_apres_magree LBs sp m m' AP) H _).
    intros a Ha. change (Z.of_nat (cells_size [C4 errv])) with 4 in Ha.
    exact (gzc_aci_client LBs sp _ 4 a gzc_aci_errnoA Ha).
  Qed.

  Lemma gzc_glob_keepA : GzCallA.GZA_GLOB_KEEP gzc_apresA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_GLOB_KEEP. intros LBs sp m m' H AP.
    apply (gzc_glob_keepH m m' H). intros a (iv & Hiv & Hr).
    pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as I1. pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as I0.
    pose proof gzc_img_below as IB. pose proof (@ATOP_range rc) as R.
    assert (T47 : ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (A0 : 0 <= AsanEmbed.ASHOFF) by (vm_compute; discriminate).
    pose proof (gzc_shad_below a ltac:(lia)) as SB.
    rewrite gzc_shadow_of_shad. unfold gzc_apresA in AP.
    apply (AP (AsanEmbed.shad a)).
    - rewrite Shadow.shad_div in SB |- *. Z.div_mod_to_equations. lia.
    - right. right. right. exists a. split; [|reflexivity].
      right. left. unfold ABase.in_ranges. exists iv. split; [exact Hiv | exact Hr].
    - intro F. exact F.
  Qed.

   
  Lemma gzc_apres_clientA : GzCallA.GZA_APRES_CLIENT gzc_psegsA gzc_apresA (gzc_aclientA AI).
  Proof.
    unfold GzCallA.GZA_APRES_CLIENT. intros LBs sp X m m' a H Ha Ca NX. exact (H a Ha Ca NX).
  Qed.

  Lemma gzc_aclient_aboveA : GzCallA.GZA_ACLIENT_ABOVE (gzc_aclientA AI).
  Proof. unfold GzCallA.GZA_ACLIENT_ABOVE. intros LBs sp a H1 H2. left. lia. Qed.

  Lemma gzc_aclient_stkshA : GzCallA.GZA_ACLIENT_STKSH (gzc_aclientA AI).
  Proof.
    unfold GzCallA.GZA_ACLIENT_STKSH. intros LBs sp a H1 H2. right. right. right.
    exists a. split; [left; lia | apply gzc_shadow_of_shad].
  Qed.

   
  Lemma gzc_xsys_imgA : forall x,
    GzCallA.gz_xsysA gzc_sched_fpA gzc_errno_addrA gzc_sys_fpA (Z_to_bv 64 gzc_RATPA) x -> 0 <= x < ABase.AIMG_HI.
  Proof.
    intros x H. unfold GzCallA.gz_xsysA in H. cbv beta in H.
    assert (S0 : 0 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) by (vm_compute; discriminate).
    assert (S1 : TrampSysStmt.SYS_END AddrAS.d_fabsent <= ABase.AIMG_HI) by (vm_compute; discriminate).
    assert (I0 : 0 <= AddrAS.img_lo) by (vm_compute; discriminate).
    pose proof gzc_errno_placeA as (E0 & E1 & _). cbv beta in E0, E1.
    destruct H as [H|[H|H]].
    - lia.
    - unfold ABase.AIMG_HI. lia.
    - unfold SchedRepSA.sched_fpSA in H.
      destruct H as [H|H];
        (match type of H with ?l <= _ < ?h =>
           assert (HB : h <= ABase.AIMG_HI) by (vm_compute; discriminate);
           assert (HL : 0 <= l) by (vm_compute; discriminate) end; lia).
  Qed.

  Lemma gzc_xsys_off_stkshA :
    GzCallA.GZA_XSYS_OFF_STKSH gzc_sched_fpA gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_XSYS_OFF_STKSH. intros x a H Ha E.
    pose proof (gzc_xsys_imgA x H) as XI.
    assert (IS : ABase.AIMG_HI <= AsanEmbed.ASHOFF) by (vm_compute; discriminate).
    pose proof (@ATOP_lo rc) as ALO.
    rewrite gzc_shadow_of_shad in E. rewrite Shadow.shad_div in E. Z.div_mod_to_equations. lia.
  Qed.

  Lemma gzc_sys_pushA : GzCallA.GZA_SYS_PUSH gzc_psegsA gzc_sys_preA.
  Proof.
    unfold GzCallA.GZA_SYS_PUSH. intros D D' m s sp tp lo q H HD Hq H1 H2 H3 SK.
    unfold TrampSysStmt.sys_pre in *. destruct H as (C1 & C2 & C3 & C4 & C5 & C6).
    pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
    assert (E : bv_unsigned (Z_to_bv 64 q) = q) by exact (wa_unsigned q ltac:(lia)).
    rewrite E.
    split; [exact C1|]. split; [exact SK|]. split; [lia|]. split; [exact C4|]. split; [lia|exact C6].
  Qed.

  Lemma gzc_sys_nextA : GzCallA.GZA_SYS_NEXT gzc_psegsA gzc_sys_preA gzc_sys_cellsA.
  Proof.
    unfold GzCallA.GZA_SYS_NEXT. intros D D2 m m' s s' sp tp lo H SC SK MI LE.
    unfold TrampSysStmt.sys_pre in *. destruct H as (C1 & C2 & C3 & C4 & C5 & C6).
    split; [exact SC|]. split; [exact SK|]. split; [lia|]. split; [exact MI|]. split; [lia|exact C6].
  Qed.

  Lemma gzc_errno_pushA : GzCallA.GZA_ERRNO_PUSH gzc_errno_preA.
  Proof.
    unfold GzCallA.GZA_ERRNO_PUSH. intros D D' m sp tp e q H Hq H1 H2.
    unfold TrampSysStmt.errno_pre in *. destruct H as (C1 & C2 & C3).
    pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
    assert (E : bv_unsigned (Z_to_bv 64 q) = q) by exact (wa_unsigned q ltac:(lia)).
    rewrite E.
    split; [exact C1|]. split; [lia|exact C3].
  Qed.

  Lemma gzc_errno_nextA : GzCallA.GZA_ERRNO_NEXT gzc_psegsA gzc_errno_preA gzc_errno_addrA.
  Proof.
    unfold GzCallA.GZA_ERRNO_NEXT. intros D D2 m m' sp tp e e' H RW LE.
    unfold TrampSysStmt.errno_pre in *. destruct H as (C1 & C2 & C3).
    split; [exact RW|]. split; [lia|exact C3].
  Qed.

  Lemma gzc_errno_zapartA : GzCallA.GZA_ERRNO_ZAPART gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_ERRNO_ZAPART. intro L. apply AFpZone.zapart_img.
    pose proof gzc_errno_placeA as (_ & E1 & _). exact E1.
  Qed.

  Lemma gzc_apres_listA : GzCallA.GZA_APRES_LIST gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_LIST, gzc_apresA. intros LBs LBs' sp X m m' H SUB a Ha Ca NX.
    apply (H a Ha); [|exact NX].
    destruct Ca as [C|[C|[(b & Hb & Hr)|(a' & Ha' & E)]]].
    - left. exact C.
    - right. left. exact C.
    - destruct (SUB b Hb) as [Hin|(k & Ek & HX)].
      + right. right. left. exists b. split; [exact Hin|exact Hr].
      + exfalso. apply NX. apply HX. subst b. destruct k as [[p A] n]. exact Hr.
    - right. right. right. exists a'. split; [|exact E].
      destruct Ha' as [Q|[Q|(c & FA & fn & Hf & Hr)]]; [left; exact Q | right; left; exact Q | right; right].
      exists c, FA, fn. split; [|exact Hr].
      destruct (SUB _ Hf) as [Hin|(k & Ek & _)]; [exact Hin|].
      destruct k as [[p A] n]. unfold GzCallA.to_ablockS in Ek. cbn in Ek. discriminate Ek.
  Qed.

  Lemma gzc_apres_wr_lawA : GzCallA.GZA_APRES_WR gzc_psegsA gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_WR. intros LBs lo sp X W m m' LA HB MU WM FW.
    exact (gzc_apres_wrA LBs lo sp X W m m' LA HB MU WM FW).
  Qed.

  Lemma gzc_sched_blocksA : GzCallA.GZA_SCHED_BLOCKS gzc_sched_repA.
  Proof.
    unfold GzCallA.GZA_SCHED_BLOCKS. intros m d X H. exact H.
  Qed.

  

  Variable gzc_LOCPA : Z.
  Hypothesis gzc_locp_imgA : 0 <= gzc_LOCPA /\ gzc_LOCPA + 48 <= ABase.AIMG_HI.
  Hypothesis gzc_locpin_xsysA :
    GzCallA.GZA_LOCPIN_XSYS gzc_sched_fpA gzc_errno_addrA gzc_sys_fpA gzc_RATPA gzc_LOCPA.
  Hypothesis gzc_aci_locale1A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= bv_unsigned (Z_to_bv 64 gzc_RATPA) - 48 /\ bv_unsigned (Z_to_bv 64 gzc_RATPA) - 48 + 8 <= snd iv.
  Hypothesis gzc_aci_locale2A : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= gzc_LOCPA + 40 /\ gzc_LOCPA + 40 + 8 <= snd iv.

   
  Lemma gzc_locp_tpA :
    0 <= bv_unsigned (Z_to_bv 64 gzc_RATPA) - 48 /\ bv_unsigned (Z_to_bv 64 gzc_RATPA) - 48 + 8 <= ABase.AIMG_HI.
  Proof. vm_compute. split; discriminate. Qed.

   
  Lemma gzc_locpin_magree : forall (P : Z -> Prop) (m m' : word -> option byte),
    DrvAgree.magree gzc_psegsA P m m' ->
    (forall a, GzCallA.gz_locale_fpA gzc_LOCPA (Z_to_bv 64 gzc_RATPA) a -> P a) ->
    GzCallA.gz_locale_pinA gzc_psegsA gzc_LOCPA m (Z_to_bv 64 gzc_RATPA) ->
    GzCallA.gz_locale_pinA gzc_psegsA gzc_LOCPA m' (Z_to_bv 64 gzc_RATPA).
  Proof.
    intros P m m' MG PP H. unfold GzCallA.gz_locale_pinA, GzCallA.gz_locale_fpA in *.
    remember (bv_unsigned (Z_to_bv 64 gzc_RATPA)) as TPV eqn:HT. clear HT.
    destruct H as (T & LR & C1 & (c & C2) & R).
    split; [exact T|]. split; [exact LR|]. split; [|split; [|exact R]].
    - destruct C1 as [WF BA]. split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. apply PP. left.
      rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
    - exists c. destruct C2 as [WF BA]. split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. apply PP. right.
      rewrite (cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
  Qed.

  Lemma gzc_locpin_apresA : GzCallA.GZA_LOCPIN_APRES gzc_psegsA gzc_apresA gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_LOCPIN_APRES. intros LBs sp X m m' H AP NX.
    refine (gzc_locpin_magree
              (fun a => AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a /\ ~ X a) m m' _ _ H).
    - intros a Ha [Ca Na]. exact (AP a Ha Ca Na).
    - intros a Fa. split; [|exact (NX a Fa)].
      unfold GzCallA.gz_locale_fpA in Fa. destruct Fa as [Fa|Fa].
      + exact (gzc_aci_client LBs sp (bv_unsigned (Z_to_bv 64 gzc_RATPA) - 48) 8 a gzc_aci_locale1A ltac:(lia)).
      + exact (gzc_aci_client LBs sp (gzc_LOCPA + 40) 8 a gzc_aci_locale2A ltac:(lia)).
  Qed.

  Lemma gzc_locpin_frameA : GzCallA.GZA_LOCPIN_FRAME gzc_psegsA gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_LOCPIN_FRAME. intros m m' lo sp H LA CHG.
    refine (gzc_locpin_magree (fun a => ~ (lo <= a < sp)) m m' (gzc_chg_magree lo sp m m' CHG) _ H).
    intros a Fa. pose proof gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    pose proof gzc_img_below as IB. unfold GzCallA.gz_locale_fpA in Fa. lia.
  Qed.

  Lemma gzc_locpin_wrA : GzCallA.GZA_LOCPIN_WR gzc_psegsA (gzc_AHEAPA AI) gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_LOCPIN_WR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    refine (gzc_locpin_magree (gzc_safeA sp) m m' (gzc_wr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    unfold GzCallA.gz_locale_fpA in Fa. lia.
  Qed.

   
  Lemma gzc_apres_shiftA : GzCallA.GZA_APRES_SHIFT gzc_apresA.
  Proof.
    unfold GzCallA.GZA_APRES_SHIFT, gzc_apresA. intros LBs lo spk sp X X' m m' LA [L1 L2] HB H XX a Ha Ca NX.
    apply (H a Ha).
    - destruct Ca as [C|[C|[C|C]]];
        [left; lia | right; left; exact C | right; right; left; exact C | right; right; right; exact C].
    - intro Xa. destruct (XX a Xa) as [X1|X1]; [exact (NX X1)|].
      pose proof (gzc_client_off_stack LBs lo sp a LA HB Ca) as OS. lia.
  Qed.

   
  Lemma gzc_aheap_posA : GzCallA.GZA_AHEAP_POS (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_POS. intros L RNG s LBs m b H Hb.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & _).
    assert (P : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity). lia.
  Qed.

   
  Lemma gzc_aclient_heapA : GzCallA.GZA_ACLIENT_HEAP (gzc_aclientA AI).
  Proof.
    unfold GzCallA.GZA_ACLIENT_HEAP. intros LBs sp a k Hk Ha. right. right. left.
    unfold ABase.in_block. exists (GzCallA.to_ablockS k). split; [exact Hk|].
    destruct k as [[p A] n]. exact Ha.
  Qed.

   
   
  Definition gzc_off_errnoA (a : Z) : Prop :=
    ~ (gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) <= a < gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4).

  Lemma gzc_ewr_magree : forall m m' : word -> option byte,
    Frame.munch [(gzc_errno_addrA (Z_to_bv 64 gzc_RATPA), gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4)] m m' ->
    Frame.wmono gzc_psegsA m m' -> DrvAgree.magree gzc_psegsA gzc_off_errnoA m m'.
  Proof.
    intros m m' MU WM a Ha OA.
    refine (DrvAgree.magree_of_munch _ _ m m' MU WM a Ha _). split; [exact OA | exact I].
  Qed.

   
  Lemma gzc_errno_boundsA :
    0 <= gzc_errno_addrA (Z_to_bv 64 gzc_RATPA)
    /\ gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <= ABase.AIMG_HI
    /\ gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <= AsanEmbed.ASHOFF.
  Proof. vm_compute. split; [discriminate|split; discriminate]. Qed.

   
  Lemma gzc_off_errno_of_b : forall B Bd : Z,
    ((gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <=? B)
     || (Bd <=? gzc_errno_addrA (Z_to_bv 64 gzc_RATPA)))%bool = true ->
    forall a, B <= a < Bd -> gzc_off_errnoA a.
  Proof.
    intros B Bd H a Ha. unfold gzc_off_errnoA. cbv beta in H |- *.
    apply Bool.orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia.
  Qed.

  Lemma gzc_aheap_ewrA : GzCallA.GZA_AHEAP_EWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_AHEAP_EWR. intros L RNG s LBs m m' tp H TP MU WM. subst tp.
    refine (AMalloc_iface.AI_frame AI L RNG s LBs m m' _ H MU WM _).
    constructor; [|constructor]. cbn [fst snd]. left. right. left.
    pose proof gzc_aci_errnoA as (iv & Hiv & H1 & H2). exists iv.
    split; [exact Hiv|]. cbn [fst snd]. cbv beta in H1, H2 |- *. lia.
  Qed.

  Lemma gzc_rauxv_ewrA : GzCallA.GZA_RAUXV_EWR gzc_psegsA gzc_rauxv_okA gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_RAUXV_EWR. intros m m' B tp H TP MU WM. subst tp.
    pose proof (gzc_ewr_magree m m' MU WM) as MG.
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). cbv beta in E0, E1, E2.
    pose proof gzc_img_below as IB.
    unfold RTlsA.rauxv_okA in H |- *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 av)])) with 8 in Ha.
      exact (gzc_off_errno_of_b DASImg.RAUXV_CELL (DASImg.RAUXV_CELL + 8) ltac:(vm_compute; reflexivity) a Ha).
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha.
      unfold gzc_off_errnoA. cbv beta. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha.
      unfold gzc_off_errnoA. cbv beta. lia.
  Qed.

  Lemma gzc_sched_ewrA : GzCallA.GZA_SCHED_EWR gzc_psegsA gzc_sched_repA gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_SCHED_EWR. intros m m' d tp H TP MU WM. subst tp.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzc_ewr_magree m m' MU WM) _ H).
    intros a Ha. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with ?Bl <= _ < ?Bd =>
         exact (gzc_off_errno_of_b Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
  Qed.

  Lemma gzc_sys_ewrA : GzCallA.GZA_SYS_EWR gzc_psegsA gzc_sys_cellsA gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_SYS_EWR. intros m m' z tp H TP MU WM. subst tp.
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzc_ewr_magree m m' MU WM) _ H).
    intros a Ha.
    exact (gzc_off_errno_of_b (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) (TrampSysStmt.SYS_END AddrAS.d_fabsent)
             ltac:(vm_compute; reflexivity) a Ha).
  Qed.

  Lemma gzc_rt_ewrA : GzCallA.GZA_RT_EWR gzc_psegsA gzc_errno_addrA gzc_RATPA gzc_rt_cellsA.
  Proof.
    unfold GzCallA.GZA_RT_EWR. intros m m' tp H TP MU WM. subst tp.
    pose proof (gzc_ewr_magree m m' MU WM) as MG.
    assert (AO : MemRel.agree_out
                   (gzc_fr [(gzc_errno_addrA (Z_to_bv 64 gzc_RATPA), gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4)])
                   m m').
    { intros x NI. apply MU. apply gzc_fr_outside. exact NI. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
                  match type of Ha with ?Bl <= _ < ?Bd =>
                    exact (gzc_off_errno_of_b Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply gzc_outside_fr; split; [|exact I];
              match type of Hx with ?Bl <= _ < ?Bd =>
                exact (gzc_off_errno_of_b Bl Bd ltac:(vm_compute; reflexivity) x Hx) end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            match type of Ha with ?Bl <= _ < ?Bd =>
              exact (gzc_off_errno_of_b Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
  Qed.

  Lemma gzc_glob_ewrA : GzCallA.GZA_GLOB_EWR gzc_psegsA gzc_errno_addrA gzc_RATPA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_GLOB_EWR. intros m m' tp G TP MU WM. subst tp.
    refine (GlobShzTopSA.glob_shzSA_magree gzc_off_errnoA m m' (gzc_ewr_magree m m' MU WM) _ G).
    intros a (y & Hy & Ey). subst a.
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). cbv beta in E0, E1, E2.
    unfold gzc_off_errnoA. cbv beta. rewrite Shadow.shad_div. Z.div_mod_to_equations. lia.
  Qed.

  Lemma gzc_stksh_ewrA : GzCallA.GZA_STKSH_EWR gzc_psegsA gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_STKSH_EWR. intros m m' sp D tp SZ SW LD S47 TP MU WM. subst tp.
    pose proof (gzc_ewr_magree m m' MU WM) as MG.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). cbv beta in E0, E1, E2.
    split.
    - unfold stk_shz0, shz0, u8ro in SZ |- *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha.
      rewrite repeat_length in Ha.
      assert (ES : AsanEmbed.ASHOFF = SHB) by reflexivity.
      unfold nshz, shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      unfold gzc_off_errnoA. cbv beta. Z.div_mod_to_equations. lia.
    - unfold stk_shw, shw in SW |- *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply Wr. exact Hi.
  Qed.

  Lemma gzc_locpin_ewrA : GzCallA.GZA_LOCPIN_EWR gzc_psegsA gzc_errno_addrA gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_LOCPIN_EWR. intros m m' tp H TP MU WM. subst tp.
    refine (gzc_locpin_magree gzc_off_errnoA m m' (gzc_ewr_magree m m' MU WM) _ H).
    intros a Fa F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. right. left. exact F.
  Qed.

   
  Lemma gzc_sched_tA : GzCallA.GZA_SCHED_T gzc_sched_repA.
  Proof.
    unfold GzCallA.GZA_SCHED_T. intros m d d' H E1 E2 E3.
    exact (SchedRepSA.sched_repSA_dstate m d d' E1 E2 E3 H).
  Qed.

   
  Lemma gzc_xsys_belowA : GzCallA.GZA_XSYS_BELOW gzc_sched_fpA gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_XSYS_BELOW. intros x H. pose proof (gzc_xsys_imgA x H) as [_ H1].
    pose proof gzc_img_below as IB. lia.
  Qed.

   
  Lemma gzc_aheap_off_shadowA : GzCallA.GZA_AHEAP_OFF_SHADOW (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_OFF_SHADOW. intros L RNG s LBs m k a H Hk Ha.
    destruct k as [[p A] n].
    change (In (ABase.mkABlock (ABase.ABHeap p) A n) LBs) in Hk.
    change (LibBlkMapA.ab3_addr (p, A, n)) with A.
    change (LibBlkMapA.ab3_size (p, A, n)) with n.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m _ H Hk) as (B1 & B2 & B3). cbn in B1, B2, B3.
    destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n H Hk) as (_ & RG & _). destruct RG as (AB & _).
    rewrite gzc_shadow_of_shad.
    pose proof (ABase.shad_in_band a Ha) as SB.
    pose proof (ABase.ablk_clear_band A (A + n) (AsanEmbed.shad a) AB ltac:(lia)) as NB. lia.
  Qed.

   
   
  Lemma gzc_sys_boundsA :
    0 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent
    /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= ABase.AIMG_HI
    /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= AsanEmbed.ASHOFF.
  Proof. vm_compute. split; [discriminate|split; discriminate]. Qed.

  

  Definition gzc_ssafeA (sp a : Z) : Prop :=
    (a < ABase.AIMG_HI /\ ~ gzc_sys_fpA a /\ gzc_off_errnoA a)
    \/ (ATOP <= a /\ sp <= a) \/ (exists y, 0 <= y < 2 ^ 47 /\ a = AsanEmbed.shad y).

  Lemma gzc_swr_outside : forall L RNG s LBs m lo sp W,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> ATOP + GzCallA.GZA_PAGE <= lo ->
    GzCallA.gz_swr_okA gzc_errno_addrA gzc_sys_fpA LBs lo sp (Z_to_bv 64 gzc_RATPA) W ->
    forall a, gzc_ssafeA sp a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros L RNG s LBs m lo sp W H LA WR a SA. pose proof gzc_img_below as IB.
    pose proof gzc_sys_boundsA as (P0 & P1 & P2).
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). cbv beta in E0, E1, E2.
    unfold GzCallA.GZA_PAGE in LA. unfold GzCallA.gz_swr_okA in WR.
    induction WR as [|iv W' OK WR' IH]; [exact I|]. destruct iv as [l h]. cbn [fst snd] in OK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [|exact IH].
    destruct OK as [[O1 O2] | [(k & Hk & O1 & O2) | [[NE O1] | [O1 O2]]]].
    - destruct SA as [(SA & _ & _) | [SA | (y & Hy & ->)]]; [lia | lia |].
      pose proof (gzc_shad_below y ltac:(lia)). lia.
    - destruct k as [[p A] n].
      change (In (ABase.mkABlock (ABase.ABHeap p) A n) LBs) in Hk.
      change (LibBlkMapA.ab3_addr (p, A, n)) with A in O1, O2.
      change (LibBlkMapA.ab3_size (p, A, n)) with n in O2.
      destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m _ H Hk) as (B1 & B2 & B3). cbn in B1, B2, B3.
      destruct SA as [(SA & _ & _) | [SA | (y & Hy & ->)]]; [lia | lia |].
      destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n H Hk) as (_ & RG & _). destruct RG as (AB & _).
      pose proof (ABase.shad_in_band y Hy) as SB.
      pose proof (ABase.ablk_clear_band A (A + n) (AsanEmbed.shad y) AB ltac:(lia)) as NB. lia.
    - intro F. pose proof (O1 a F) as SF. cbv beta in SF.
      destruct SA as [(_ & NS & _) | [SA | (y & Hy & ->)]].
      + exact (NS SF).
      + lia.
      + rewrite Shadow.shad_div in SF. Z.div_mod_to_equations. lia.
    - cbv beta in O1, O2. intro F.
      destruct SA as [(_ & _ & NE) | [SA | (y & Hy & ->)]].
      + unfold gzc_off_errnoA in NE. cbv beta in NE. lia.
      + lia.
      + rewrite Shadow.shad_div in F. Z.div_mod_to_equations. lia.
  Qed.

  Lemma gzc_swr_magree : forall L RNG s LBs m m' lo sp W,
    AMalloc_iface.AHEAP AI L RNG s LBs m -> ATOP + GzCallA.GZA_PAGE <= lo ->
    GzCallA.gz_swr_okA gzc_errno_addrA gzc_sys_fpA LBs lo sp (Z_to_bv 64 gzc_RATPA) W ->
    Frame.munch W m m' -> Frame.wmono gzc_psegsA m m' ->
    DrvAgree.magree gzc_psegsA (gzc_ssafeA sp) m m'.
  Proof.
    intros L RNG s LBs m m' lo sp W H LA WR MU WM a Ha SA.
    exact (DrvAgree.magree_of_munch _ W m m' MU WM a Ha (gzc_swr_outside L RNG s LBs m lo sp W H LA WR a SA)).
  Qed.

   
  Lemma gzc_ssafe_of_b : forall sp B Bd : Z,
    ((Bd <=? ABase.AIMG_HI)
     && ((TrampSysStmt.SYS_END AddrAS.d_fabsent <=? B) || (Bd <=? TrampSysStmt.PLAN_TAB AddrAS.d_fabsent))
     && ((gzc_errno_addrA (Z_to_bv 64 gzc_RATPA) + 4 <=? B)
         || (Bd <=? gzc_errno_addrA (Z_to_bv 64 gzc_RATPA))))%bool = true ->
    forall a, B <= a < Bd -> gzc_ssafeA sp a.
  Proof.
    intros sp B Bd H a Ha. left. cbv beta in H.
    apply Bool.andb_true_iff in H. destruct H as [H H3]. apply Bool.andb_true_iff in H. destruct H as [H1 H2].
    apply Z.leb_le in H1. apply Bool.orb_true_iff in H2. apply Bool.orb_true_iff in H3.
    split; [lia|]. split.
    - cbv beta. destruct H2 as [H2|H2]; apply Z.leb_le in H2; lia.
    - unfold gzc_off_errnoA. cbv beta. destruct H3 as [H3|H3]; apply Z.leb_le in H3; lia.
  Qed.

  Lemma gzc_aheap_swrA :
    GzCallA.GZA_AHEAP_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_AHEAP_SWR. intros L RNG s LBs m m' lo sp W tp H TP LA S47 MU WM WR. subst tp.
    refine (AMalloc_iface.AI_frame AI L RNG s LBs m m' W H MU WM _).
    unfold GzCallA.gz_swr_okA in WR. unfold GzCallA.GZA_PAGE in LA.
    eapply Forall_impl; [|exact WR]. intros [l h] OK. cbn [fst snd] in OK |- *.
    destruct OK as [[O1 O2] | [(k & Hk & O1 & O2) | [[NE O1] | [O1 O2]]]].
    - left. left. lia.
    - right. left. exists (GzCallA.to_ablockS k). split; [exact Hk|].
      destruct k as [[p A] n].
      change (LibBlkMapA.ab3_addr (p, A, n)) with A in O1, O2.
      change (LibBlkMapA.ab3_size (p, A, n)) with n in O2.
      unfold GzCallA.to_ablockS. cbn [fst snd ABase.ab_addr ABase.ab_size]. lia.
    - left. right. left. pose proof gzc_aci_sysA as (iv & Hiv & H1 & H2). exists iv. split; [exact Hiv|].
      pose proof (O1 l ltac:(lia)) as F1. pose proof (O1 (h - 1) ltac:(lia)) as F2. cbv beta in F1, F2. lia.
    - left. right. left. pose proof gzc_aci_errnoA as (iv & Hiv & H1 & H2). exists iv. split; [exact Hiv|].
      cbv beta in H1, H2, O1, O2. lia.
  Qed.

  Lemma gzc_rauxv_swrA :
    GzCallA.GZA_RAUXV_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_rauxv_okA gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_RAUXV_SWR. intros L RNG s LBs m m' lo sp W tp B H HH TP LA S47 SB MU WM WR. subst tp.
    pose proof (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold RTlsA.rauxv_okA in H |- *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha.
      change (Z.of_nat (cells_size [C8 (Z_to_bv 64 av)])) with 8 in Ha.
      exact (gzc_ssafe_of_b sp DASImg.RAUXV_CELL (DASImg.RAUXV_CELL + 8) ltac:(vm_compute; reflexivity) a Ha).
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. right. left. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. right. left. lia.
  Qed.

  Lemma gzc_sched_swrA :
    GzCallA.GZA_SCHED_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_sched_repA gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_SCHED_SWR. intros L RNG s LBs m m' lo sp W tp d H HH TP LA S47 MU WM WR. subst tp.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with ?Bl <= _ < ?Bd =>
         exact (gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
  Qed.

  Lemma gzc_rt_swrA :
    GzCallA.GZA_RT_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA gzc_rt_cellsA.
  Proof.
    unfold GzCallA.GZA_RT_SWR. intros L RNG s LBs m m' lo sp W tp H HH TP LA S47 MU WM WR. subst tp.
    pose proof (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (gzc_swr_outside L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (gzc_fr W) m m').
    { intros x NI. apply MU. apply gzc_fr_outside. exact NI. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold RtCellsA.rt_cellsA, RtCellsA.rt_asan_mem, RtCellsA.rt_layoutA, shbase_ok, uar_on in H |- *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
                  match type of Ha with ?Bl <= _ < ?Bd =>
                    exact (gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply gzc_outside_fr; apply OUT;
              match type of Hx with ?Bl <= _ < ?Bd =>
                exact (gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) x Hx) end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            match type of Ha with ?Bl <= _ < ?Bd =>
              exact (gzc_ssafe_of_b sp Bl Bd ltac:(vm_compute; reflexivity) a Ha) end).
  Qed.

  Lemma gzc_glob_swrA :
    GzCallA.GZA_GLOB_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_GLOB_SWR. intros L RNG s LBs m m' lo sp W tp G HH TP LA S47 MU WM WR. subst tp.
    exact (GlobShzTopSA.glob_shzSA_magree (gzc_ssafeA sp) m m'
             (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) (fun a Hs => or_intror (or_intror Hs)) G).
  Qed.

  Lemma gzc_stksh_swrA :
    GzCallA.GZA_STKSH_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_STKSH_SWR. intros L RNG s LBs m m' lo sp W tp D SZ SW HH TP LA S47 LD MU WM WR. subst tp.
    pose proof (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (@ATOP_lo rc) as ALO. unfold GzCallA.GZA_PAGE in LA.
    split.
    - unfold stk_shz0, shz0, u8ro in SZ |- *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha. right. right.
      rewrite repeat_length in Ha.
      exists (8 * (a - AsanEmbed.ASHOFF)). split; [|symmetry; apply AMalloc_iface.shad_unshad].
      assert (ES : AsanEmbed.ASHOFF = SHB) by reflexivity.
      unfold nshz, shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      Z.div_mod_to_equations. lia.
    - unfold stk_shw, shw in SW |- *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply Wr. exact Hi.
  Qed.

  Lemma gzc_locpin_swrA :
    GzCallA.GZA_LOCPIN_SWR gzc_psegsA (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_LOCPIN_SWR. intros L RNG s LBs m m' lo sp W tp H HH TP LA S47 MU WM WR. subst tp.
    refine (gzc_locpin_magree (gzc_ssafeA sp) m m' (gzc_swr_magree L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Fa. left. pose proof gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    split; [unfold GzCallA.gz_locale_fpA in Fa; lia|]. split.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. left. exact F.
    - intro F. apply (gzc_locpin_xsysA a Fa). unfold GzCallA.gz_xsysA. right. left. exact F.
  Qed.

   
  Lemma gzc_sys_fp_rangeA : GzCallA.GZA_SYS_FP_RANGE gzc_SYS_BA gzc_sys_fpA.
  Proof. unfold GzCallA.GZA_SYS_FP_RANGE. intros a H. exact H. Qed.

   
  Lemma gzc_aheap_xsysA : GzCallA.GZA_AHEAP_XSYS (gzc_AHEAPA AI) gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_AHEAP_XSYS. intros L RNG s LBs m b a H Hb Ha F.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & _).
    pose proof gzc_sys_boundsA as (P0 & P1 & P2).
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). cbv beta in E0, E1, E2, F.
    destruct F as [F|F]; lia.
  Qed.

   
  Lemma gzc_errno_amemA : GzCallA.GZA_ERRNO_AMEM gzc_errno_addrA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_ERRNO_AMEM, LayoutA.amem_rng. left.
    pose proof gzc_errno_boundsA as (E0 & E1 & E2). assert (ES : AsanEmbed.ASHOFF = SHB) by reflexivity.
    cbv beta in E0, E2 |- *. lia.
  Qed.

  

  Lemma gzc_aheap_blk_eqA : GzCallA.GZA_AHEAP_BLK_EQ (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_BLK_EQ. intros L RNG s LBs m k1 k2 a H H1 H2 A1 A2.
    destruct k1 as [[p1 a1] n1]. destruct k2 as [[p2 a2] n2].
    change (In (ABase.mkABlock (ABase.ABHeap p1) a1 n1) LBs) in H1.
    change (In (ABase.mkABlock (ABase.ABHeap p2) a2 n2) LBs) in H2.
    change (LibBlkMapA.ab3_addr (p1, a1, n1)) with a1 in A1.
    change (LibBlkMapA.ab3_size (p1, a1, n1)) with n1 in A1.
    change (LibBlkMapA.ab3_addr (p2, a2, n2)) with a2 in A2.
    change (LibBlkMapA.ab3_size (p2, a2, n2)) with n2 in A2.
    destruct (N.eq_dec p1 p2) as [EP|NP].
    - subst p2.
      destruct (gzc_hb_unique LBs p1 a1 n1 a2 n2 (AMalloc_iface.AI_hb_ids AI L RNG s LBs m H) H1 H2) as [EA EN].
      subst a2 n2. reflexivity.
    - exfalso.
      assert (NB : ABase.mkABlock (ABase.ABHeap p1) a1 n1 <> ABase.mkABlock (ABase.ABHeap p2) a2 n2).
      { intro E. apply NP. congruence. }
      destruct (AMalloc_iface.AI_blocks_disjoint AI L RNG s LBs m _ _ H H1 H2 NB) as [D|D]; cbn in D; lia.
  Qed.

   
  Lemma gzc_aheap_off_xsysA :
    GzCallA.GZA_AHEAP_OFF_XSYS (gzc_AHEAPA AI) gzc_sched_fpA gzc_errno_addrA gzc_sys_fpA gzc_RATPA.
  Proof.
    unfold GzCallA.GZA_AHEAP_OFF_XSYS. intros L RNG s LBs m b a H Hb Ha F.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & _).
    pose proof (gzc_xsys_imgA a F) as [_ X1]. lia.
  Qed.

   
  Lemma gzc_errno_alignA : GzCallA.GZA_ERRNO_ALIGN gzc_errno_addrA gzc_RATPA.
  Proof. exact (proj2 (proj2 gzc_errno_placeA)). Qed.

   
  Lemma gzc_aheap_off_localeA : GzCallA.GZA_AHEAP_OFF_LOCALE (gzc_AHEAPA AI) gzc_RATPA gzc_LOCPA.
  Proof.
    unfold GzCallA.GZA_AHEAP_OFF_LOCALE. intros L RNG s LBs m b a H Hb Ha F.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & _).
    pose proof gzc_locp_tpA as [T0 T1]. pose proof gzc_locp_imgA as [L0 L1].
    unfold GzCallA.gz_locale_fpA in F. lia.
  Qed.

   
  Lemma gzc_aheap_id_eqA : GzCallA.GZA_AHEAP_ID_EQ (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_ID_EQ. intros L RNG s LBs m k1 k2 H H1 H2 E.
    destruct k1 as [[p1 a1] n1]. destruct k2 as [[p2 a2] n2]. cbn [fst] in E. subst p2.
    change (In (ABase.mkABlock (ABase.ABHeap p1) a1 n1) LBs) in H1.
    change (In (ABase.mkABlock (ABase.ABHeap p1) a2 n2) LBs) in H2.
    destruct (gzc_hb_unique LBs p1 a1 n1 a2 n2 (AMalloc_iface.AI_hb_ids AI L RNG s LBs m H) H1 H2) as [EA EN].
    subst a2 n2. reflexivity.
  Qed.

   
  

  Lemma gzc_aheap_winA : GzCallA.GZA_AHEAP_WIN (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_WIN. intros L RNG s LBs m [[p A] n0] B n H Hk HB HE Hn.
    change (In (ABase.mkABlock (ABase.ABHeap p) A n0) LBs) in Hk.
    change (LibBlkMapA.ab3_addr (p, A, n0)) with A in HB, HE.
    change (LibBlkMapA.ab3_size (p, A, n0)) with n0 in HE.
    destruct (AMalloc_iface.AI_block AI L RNG s LBs m p A n0 H Hk)
      as (N1 & RG & _ & _ & _ & _ & _ & RLO & RHI & M1 & M2 & R1 & R2 & RR & RW).
    destruct RG as (AB & _ & _ & _).
    assert (M1' : RLO mod 64 = 0) by (Z.div_mod_to_equations; lia).
    assert (M2' : RHI mod 64 = 0) by (Z.div_mod_to_equations; lia).
    assert (Q : ABase.AREQMAX <= 2 ^ 40) by (vm_compute; discriminate).
    pose proof gzc_img_pos as P0.
    split.
    - split; [|split; [lia|]].
      + unfold amem_rng. destruct AB as [[a1 a2]|[a1 a2]].
        * left. assert (K : ABase.KLS + 8 <= SHB) by (vm_compute; discriminate). lia.
        * right. pose proof (ABase.ablk_lin A (A + n0) (or_intror (conj a1 a2))) as (_ & _ & _ & I4).
          match type of a1 with ?k <= _ => assert (K : HIGHMEM_LO <= k) by (vm_compute; discriminate) end. lia.
      + exists RLO, RHI. split; [exact M1'|]. split; [exact M2'|]. split; [lia|]. split; [lia|].
        unfold shw. rewrite gzc_shadow_of_shad.
        replace (Z.of_nat (nshz RLO (RHI - RLO))) with (AsanEmbed.shlen (RHI - RLO)); [exact RW|].
        unfold nshz, AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations; lia.
    - unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RR| |].
      + apply Shadow.shad_mono. Z.div_mod_to_equations; lia.
      + rewrite !Shadow.shad_div. unfold AsanEmbed.shlen. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations; lia.
  Qed.

  

  Lemma gzc_sys_winA : GzCallA.GZA_SYS_WIN AddrAS.img_lo AddrAS.img_hi gzc_SYS_BA gzc_glob_shzA.
  Proof.
    unfold GzCallA.GZA_SYS_WIN. intros L RNG m lo FP G.
    destruct (GlobShzTopSA.gs_spineTopSA m G) as [_ W].
    destruct FP as (_ & _ & _ & FS).
    split.
    - split; [|split].
      + unfold amem_rng. left. vm_compute. split; discriminate.
      + vm_compute. discriminate.
      + exists (64 * (TrampSysStmt.PLAN_TAB gzc_SYS_BA / 64)), (64 * ((TrampSysStmt.SYS_END gzc_SYS_BA + 63) / 64)).
        split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
        split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|].
        unfold shw in W |- *.
        eapply Shadow.wr_at_sub; [exact W | vm_compute; discriminate | vm_compute; discriminate].
    - unfold CalleeF6a.win_shad_rng.
      eapply ExecF.rng_sub; [exact FS | vm_compute; discriminate | vm_compute; discriminate].
  Qed.

   
  Lemma gzc_aheap_above_imgA : GzCallA.GZA_AHEAP_ABOVE_IMG AddrAS.img_hi (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_ABOVE_IMG. intros L RNG s LBs m b H Hb.
    destruct (AMalloc_iface.AI_block_bounds AI L RNG s LBs m b H Hb) as (B1 & _). exact B1.
  Qed.

   
  

  Lemma gzc_aheap_imemA : GzCallA.GZA_AHEAP_IMEM (gzc_AHEAPA AI).
  Proof.
    unfold GzCallA.GZA_AHEAP_IMEM. intros L RNG st LB m H.
    pose proof (AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as AC.
    unfold ABase.artcells in AC.
    destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
    unfold CalleeIF6a.rt_imem_slots.
    split; [exact G3|]. split; [exact G7 | exact G4].
  Qed.
End GzCallInstSA.
