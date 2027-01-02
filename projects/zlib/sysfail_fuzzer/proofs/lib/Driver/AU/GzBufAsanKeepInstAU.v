(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg TrampSysStmtSAU RTlsA SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU ArmStmtSAU GzCallInstSAU TrampSysStmt2SAU GzBufAsanKeepAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.



Definition GZA_AHEAP_FAKE_AL64 (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (c F n : Z),
    AHEAPS L RNG s LBs m -> In (ABase.mkABlock (ABase.ABFake c) F n) LBs -> F mod 64 = 0 /\ n mod 64 = 0.

Section GzBufAsanKeepInstAU.
  Context {rc : runConstT}.
   
  Variable AI : AMalloc_iface.AMallocIface.
  Variables (atraces_okS aresv_okS : alayout -> Prop).

  #[local] Abbreviation cpreI :=
    (@GzCallAU.gz_call_preA rc psegsI AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI)
       GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
       GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
       atraces_okS aresv_okS).
  #[local] Abbreviation cpostI :=
    (@GzCallAU.gz_call_postA rc psegsI (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
       GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
       GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).

   
  Lemma gzk_u8ro_same : forall (m m' : mem) (a : Z) (bs : list byte),
    u8ro psegsI m a bs ->
    (forall i, (i < length bs)%nat -> m' (Mem.wa (a + Z.of_nat i)) = m (Mem.wa (a + Z.of_nat i))) ->
    u8ro psegsI m' a bs.
  Proof.
    intros m m' a bs HB HS. unfold u8ro, Mem.bytes_at in HB |- *. destruct HB as (A0 & A1 & A2).
    split; [exact A0 |]. split; [exact A1 |].
    intros i Hi. unfold Mem.mrd. rewrite (HS i Hi). exact (A2 i Hi).
  Qed.

  Lemma gzk_wr_at_keep : forall (m m' : mem) (a n : Z),
    Mem.wr_at psegsI m a n ->
    (forall i, 0 <= i < n -> wview psegsI m (Mem.wa (a + i)) <> None -> wview psegsI m' (Mem.wa (a + i)) <> None) ->
    Mem.wr_at psegsI m' a n.
  Proof.
    intros m m' a n (W0 & W1 & W2) HK. split; [exact W0 |]. split; [exact W1 |].
    intros i Hi. exact (HK i Hi (W2 i Hi)).
  Qed.

   
  Lemma gzk_nshz_al : forall P n, P mod 8 = 0 -> n mod 8 = 0 -> 0 < n -> Z.of_nat (nshz P n) = n / 8.
  Proof.
    intros P n HP Hn Hn0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id; Z.div_mod_to_equations; lia.
  Qed.

   
  Lemma gzk_shw_sub : forall (m : mem) (R0 R1 Q0 Q1 : Z),
    R0 mod 64 = 0 -> R1 mod 64 = 0 -> Q0 mod 64 = 0 -> Q1 mod 64 = 0 -> R0 <= Q0 -> Q0 < Q1 -> Q1 <= R1 ->
    shw psegsI m R0 (R1 - R0) -> shw psegsI m Q0 (Q1 - Q0).
  Proof.
    intros m R0 R1 Q0 Q1 A0 A1 B0 B1 L0 L1 L2 H. unfold shw in *.
    rewrite (gzk_nshz_al R0 (R1 - R0)) in H by (Z.div_mod_to_equations; lia).
    rewrite (gzk_nshz_al Q0 (Q1 - Q0)) by (Z.div_mod_to_equations; lia).
    destruct H as (W0 & W1 & W2).
    assert (SQ : shadow_of Q0 = shadow_of R0 + (Q0 - R0) / 8).
    { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    rewrite SQ. split; [| split].
    - assert (0 <= (Q0 - R0) / 8) by (apply Z.div_pos; lia). lia.
    - clear - W1 A0 A1 B0 B1 L0 L1 L2. Z.div_mod_to_equations. lia.
    - intros i Hi. replace (shadow_of R0 + (Q0 - R0) / 8 + i) with (shadow_of R0 + ((Q0 - R0) / 8 + i)) by lia.
      apply W2. clear - Hi A0 A1 B0 B1 L0 L1 L2. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gzk_shadow_byte : forall (B n : Z) (i : nat), 0 <= B -> 0 < n -> (i < nshz B n)%nat ->
    exists x, B <= x < B + n /\ shadow_of x = shadow_of B + Z.of_nat i.
  Proof.
    intros B n i HB Hn Hi. unfold nshz in Hi. rewrite !Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi.
    exists (Z.max B (8 * (B / 8 + Z.of_nat i))). unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
    change (2 ^ 3) with 8. split.
    - Z.div_mod_to_equations. lia.
    - destruct (Nat.eq_dec i 0) as [E | E].
      + subst i. rewrite Z.max_l by (Z.div_mod_to_equations; lia). cbn. lia.
      + rewrite Z.max_r by (Z.div_mod_to_equations; lia).
        rewrite Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

   
  Lemma gzk_stackA : forall (D TICKS : Z) (L : alayout) (RNG RNG' : footprint) (m m' : mem) (st st' : PStateA)
      (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z)
      (X : Z -> Prop) (buf len : Z),
    cpreI D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= D -> 0 <= len ->
    cpostI D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall x, buf <= x < buf + len -> bv_unsigned sp <= x < 2 ^ 47) ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    (forall a, X a -> amem_rng a 1) ->
    TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA m' RNG' buf len.
  Proof.
    intros D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
           Hpre HD HL CP HSTK HNX HXA HBA.
    unfold TrampSysStmt2SAU.buf_asanA in HBA |- *.
    destruct HBA as [L0 | (SH & AW & WS & RG)]; [left; exact L0 |].
    destruct (Z.eq_dec len 0) as [L0 | NZ]; [left; exact L0 | right].
    assert (HL1 : 0 < len) by lia.
     
    destruct Hpre as [(_ & _ & _ & _ & _ & SP6 & _ & _ & PG & _) (XTP & _)].
    unfold TrampSysStmt.sys_pre in SP6. destruct SP6 as (_ & _ & LOD & _).
    unfold GzCallAU.GZA_PAGE in PG.
     
    destruct CP as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
    pose proof (HSTK buf ltac:(lia)) as (SB0 & _).
    pose proof (HSTK (buf + len - 1) ltac:(lia)) as (_ & SB1).
    pose proof (@ATOP_lo rc) as ALO.
    destruct AW as (AM & AN & RLO & RHI & R0 & R1 & RL & RH & SW).
    change (amem_rng buf (len + 8)) in AM. change (shw psegsI m RLO (RHI - RLO)) in SW.
    assert (HM : LayoutA.HIGHMEM_LO <= buf /\ buf + (len + 8) <= 2 ^ 47).
    { unfold amem_rng in AM. destruct AM as [AM | AM]; [| exact AM].
      exfalso. unfold SHB in AM. clear - AM SB0 LOD PG HD ALO HL1. lia. }
     
    assert (KEEP : forall y, ATOP <= y < 2 ^ 47 -> LayoutA.HIGHMEM_LO <= y ->
              m' (Mem.wa (shadow_of y)) = m (Mem.wa (shadow_of y))
              /\ (wview psegsI m (Mem.wa (shadow_of y)) <> None -> wview psegsI m' (Mem.wa (shadow_of y)) <> None)).
    { intros y Hy Hh.
      apply (GzCallInstSAU.gzc_apres_clientA AI _ _ _ m m' (shadow_of y) AP).
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - exact (GzCallInstSAU.gzc_aclient_stkshA AI _ _ y (proj1 Hy) (proj2 Hy)).
      - intros [HX | HXS].
        + pose proof (HXA _ HX) as HA.
          apply (LayoutA.shadow_apart y 1 (shadow_of y) 1 y); [| exact HA | lia | lia].
          unfold amem_rng. right. lia.
        + rewrite XTP in HXS. exact (GzCallInstSAU.gzc_xsys_off_stkshA _ y HXS Hy eq_refl). }
    split; [| split; [| split]].
    -  
      destruct SH as (r & Hr & Hu). exists r. split; [exact Hr |].
      apply (gzk_u8ro_same m m' _ _ Hu).
      intros i Hi.
      assert (Hi' : (i < nshz buf len)%nat).
      { unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn in Hi.
        pose proof (nshz_pos buf len ltac:(lia) HL1). lia. }
      destruct (gzk_shadow_byte buf len i ltac:(lia) HL1 Hi') as (x & Hx & Ex).
      rewrite <- Ex. pose proof (HSTK x Hx) as (Hx0 & Hx1).
      exact (proj1 (KEEP x ltac:(lia) ltac:(lia))).
    -  
      split; [exact AM |]. split; [exact AN |].
      assert (QX : exists Q0 Q1, Q0 mod 64 = 0 /\ Q1 mod 64 = 0 /\ RLO <= Q0 /\ Q0 <= buf /\ buf + len <= Q1
                     /\ Q1 <= RHI /\ Q0 < Q1 /\ buf - 63 <= Q0 /\ Q1 <= 2 ^ 47 /\ LayoutA.HIGHMEM_LO <= Q0).
      { exists (64 * (buf / 64)), (64 * ((buf + len + 63) / 64)).
        unfold LayoutA.HIGHMEM_LO in *. clear - R0 R1 RL RH HL1 SB0 SB1 HM. Z.div_mod_to_equations. lia. }
      destruct QX as (Q0 & Q1 & QA0 & QA1 & QB0 & QB1 & QB2 & QB3 & QB4 & QB5 & QB6 & QB7).
      exists Q0, Q1. split; [exact QA0 |]. split; [exact QA1 |].
      split; [exact QB1 |]. split; [exact QB2 |].
      pose proof (gzk_shw_sub m RLO RHI Q0 Q1 R0 R1 QA0 QA1 QB0 QB4 QB3 SW) as SQ.
      unfold shw in SQ |- *.
      rewrite (gzk_nshz_al Q0 (Q1 - Q0)) in SQ |- * by (clear - QA0 QA1 QB4; Z.div_mod_to_equations; lia).
      apply (gzk_wr_at_keep m m' _ _ SQ).
      intros i Hi HW.
      assert (EY : shadow_of Q0 + i = shadow_of (Q0 + 8 * i)).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite (Z.mul_comm 8 i), Z.div_add by lia. lia. }
      rewrite EY in HW |- *.
      apply (proj2 (KEEP (Q0 + 8 * i)
                      ltac:(clear - QA0 QA1 QB4 QB5 QB6 Hi SB0 LOD PG HD ALO; Z.div_mod_to_equations; lia)
                      ltac:(clear - QB7 Hi; lia))).
      exact HW.
    -  
      unfold CalleeF6a.win_shad_rng in WS |- *.
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK WS).
      apply AFpZone.zapart_hi.
      rewrite <- !GzCallInstSAU.gzc_shadow_of_shad. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. clear - SB0 LOD PG HD ALO. Z.div_mod_to_equations. lia.
    -  
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK RG). apply AFpZone.zapart_atop. lia.
  Qed.

  

  Lemma gzk_zapart_amem : forall (L : alayout) (lo n : Z), amem_rng lo n -> 0 <= n -> AFpZone.zapart L lo n.
  Proof.
    intros L lo n HA Hn. pose proof (@ATOP_hi rc) as AHI.
    unfold amem_rng in HA. destruct HA as [(H0 & H1) | (H0 & H1)].
    - apply AFpZone.zapart_low. rewrite <- GzCallInstSAU.gzc_shadow_of_shad.
      pose proof GzCallInstSAU.gzc_img_pos as IP.
      unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (0 <= ABase.AIMG_HI / 8) by (apply Z.div_pos; lia). lia.
    - apply AFpZone.zapart_hi. rewrite <- GzCallInstSAU.gzc_shadow_of_shad.
      unfold shadow_of, SHB, LayoutA.HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
  Qed.

  Lemma gzk_hull_amem : forall (B n : Z), amem_rng B (n + 8) -> 0 < n ->
    amem_rng (64 * (B / 64)) (64 * ((B + n + 63) / 64) - 64 * (B / 64)).
  Proof.
    intros B n HA Hn. unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in *.
    destruct HA as [HA | HA]; [left | right]; Z.div_mod_to_equations; lia.
  Qed.

   
  Hypothesis H_FAKE64 : GZA_AHEAP_FAKE_AL64 (AMalloc_iface.AHEAP AI).

  

  Lemma gzk_fakeA : forall (D TICKS : Z) (L : alayout) (RNG RNG' : footprint) (m m' : mem) (st st' : PStateA)
      (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z)
      (X : Z -> Prop) (buf len : Z),
    cpreI D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= len ->
    cpostI D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall x, buf <= x < buf + len -> exists c F n,
        In (ABase.mkABlock (ABase.ABFake c) F n) (GzCallAU.gz_blocksA LB LBL FK) /\ F <= x < F + n) ->
    (forall a, X a -> amem_rng a 1) ->
    TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA m' RNG' buf len.
  Proof.
    intros D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
           Hpre HL CP HFK HXA HBA.
    unfold TrampSysStmt2SAU.buf_asanA in HBA |- *.
    destruct HBA as [L0 | (SH & AW & WS & RG)]; [left; exact L0 |].
    destruct (Z.eq_dec len 0) as [L0 | NZ]; [left; exact L0 | right].
    assert (HL1 : 0 < len) by lia.
    destruct Hpre as [(AH0 & _) (XTP & _)].
    destruct CP as ((FPK & _ & _ & _ & _ & _ & AP & _) & _).
     
    assert (FRM : forall c F n, In (ABase.mkABlock (ABase.ABFake c) F n) (GzCallAU.gz_blocksA LB LBL FK) ->
              F mod 64 = 0 /\ n mod 64 = 0 /\ ABase.al_fake L <= F /\ F + n <= ABase.al_fake L + 11571200).
    { intros c F n HIN. destruct (H_FAKE64 _ _ _ _ _ c F n AH0 HIN) as (FA & NA).
      destruct (AMalloc_iface.AI_zone AI _ _ _ _ _ AH0) as (_ & ZF).
      destruct (ZF c F n HIN) as (ZF0 & ZF1 & _). tauto. }
     
    assert (HULL : forall y, 64 * (buf / 64) <= y < 64 * ((buf + len + 63) / 64) -> exists c F n,
              In (ABase.mkABlock (ABase.ABFake c) F n) (GzCallAU.gz_blocksA LB LBL FK) /\ F <= y < F + n).
    { intros y Hy.
      destruct (HFK (Z.max buf (64 * (y / 64))) ltac:(clear - Hy HL1; Z.div_mod_to_equations; lia))
        as (c & F & n & HIN & HX).
      destruct (FRM c F n HIN) as (FA & NA & _ & _).
      exists c, F, n. split; [exact HIN |]. clear - Hy HX FA NA HL1. Z.div_mod_to_equations. lia. }
    destruct AW as (AM & AN & RLO & RHI & R0 & R1 & RL & RH & SW).
    change (amem_rng buf (len + 8)) in AM. change (shw psegsI m RLO (RHI - RLO)) in SW.
    pose proof (gzk_hull_amem buf len AM HL1) as HAM.
    assert (IS : ABase.AIMG_HI <= SHB) by (vm_compute; discriminate).
    assert (B0 : 0 <= buf) by (unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in AM; destruct AM; lia).
     
    assert (KEEP : forall y, (exists c F n, In (ABase.mkABlock (ABase.ABFake c) F n) (GzCallAU.gz_blocksA LB LBL FK)
                                /\ F <= y < F + n) -> amem_rng y 1 ->
              m' (Mem.wa (shadow_of y)) = m (Mem.wa (shadow_of y))
              /\ (wview psegsI m (Mem.wa (shadow_of y)) <> None -> wview psegsI m' (Mem.wa (shadow_of y)) <> None)).
    { intros y HY Hya.
      apply (GzCallInstSAU.gzc_apres_clientA AI _ _ _ m m' (shadow_of y) AP).
      - unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in Hya. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. destruct Hya as [Hya | Hya]; Z.div_mod_to_equations; lia.
      - right. right. right. exists y. split; [right; right; exact HY |].
        apply GzCallInstSAU.gzc_shadow_of_shad.
      - intros [HX | HXS].
        + exact (LayoutA.shadow_apart y 1 (shadow_of y) 1 y Hya (HXA _ HX) ltac:(lia) ltac:(lia)).
        + rewrite XTP in HXS. pose proof (GzCallInstSAU.gzc_xsys_imgA _ HXS) as XI.
          unfold shadow_of in XI. rewrite Z.shiftr_div_pow2 in XI by lia. change (2 ^ 3) with 8 in XI.
          unfold amem_rng, LayoutA.HIGHMEM_LO in Hya. destruct Hya as [Hya | Hya]; Z.div_mod_to_equations; lia. }
    split; [| split; [| split]].
    -  
      destruct SH as (r & Hr & Hu). exists r. split; [exact Hr |].
      apply (gzk_u8ro_same m m' _ _ Hu).
      intros i Hi.
      assert (Hi' : (i < nshz buf len)%nat).
      { unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn in Hi.
        pose proof (nshz_pos buf len B0 HL1). lia. }
      destruct (gzk_shadow_byte buf len i B0 HL1 Hi') as (x & Hx & Ex).
      rewrite <- Ex.
      exact (proj1 (KEEP x (HFK x Hx) ltac:(unfold amem_rng in AM |- *; destruct AM; [left | right]; lia))).
    -  
      split; [exact AM |]. split; [exact AN |].
      assert (QX : exists Q0 Q1, Q0 = 64 * (buf / 64) /\ Q1 = 64 * ((buf + len + 63) / 64)
                     /\ Q0 mod 64 = 0 /\ Q1 mod 64 = 0 /\ RLO <= Q0 /\ Q0 <= buf /\ buf + len <= Q1
                     /\ Q1 <= RHI /\ Q0 < Q1 /\ amem_rng Q0 (Q1 - Q0)).
      { exists (64 * (buf / 64)), (64 * ((buf + len + 63) / 64)).
        assert (AR : (64 * (buf / 64)) mod 64 = 0 /\ (64 * ((buf + len + 63) / 64)) mod 64 = 0
                     /\ RLO <= 64 * (buf / 64) /\ 64 * (buf / 64) <= buf /\ buf + len <= 64 * ((buf + len + 63) / 64)
                     /\ 64 * ((buf + len + 63) / 64) <= RHI /\ 64 * (buf / 64) < 64 * ((buf + len + 63) / 64))
          by (clear - R0 R1 RL RH HL1; Z.div_mod_to_equations; lia).
        split; [reflexivity |]. split; [reflexivity |]. tauto. }
      destruct QX as (Q0 & Q1 & EQ0 & EQ1 & QA0 & QA1 & QB0 & QB1 & QB2 & QB3 & QB4 & QAM).
      exists Q0, Q1. split; [exact QA0 |]. split; [exact QA1 |]. split; [exact QB1 |]. split; [exact QB2 |].
      pose proof (gzk_shw_sub m RLO RHI Q0 Q1 R0 R1 QA0 QA1 QB0 QB4 QB3 SW) as SQ.
      unfold shw in SQ |- *.
      rewrite (gzk_nshz_al Q0 (Q1 - Q0)) in SQ |- * by (clear - QA0 QA1 QB4; Z.div_mod_to_equations; lia).
      apply (gzk_wr_at_keep m m' _ _ SQ).
      intros i Hi HW.
      assert (EY : shadow_of Q0 + i = shadow_of (Q0 + 8 * i)).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite (Z.mul_comm 8 i), Z.div_add by lia. lia. }
      rewrite EY in HW |- *.
      apply (proj2 (KEEP (Q0 + 8 * i)
                      (HULL (Q0 + 8 * i) ltac:(rewrite <- EQ0, <- EQ1; clear - QA0 QA1 QB4 Hi; Z.div_mod_to_equations; lia))
                      ltac:(clear - QAM QA0 QA1 QB4 Hi; unfold amem_rng in *; Z.div_mod_to_equations; lia))).
      exact HW.
    -  
      unfold CalleeF6a.win_shad_rng in WS |- *.
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK WS).
      destruct (HFK buf ltac:(lia)) as (c0 & F0 & n0 & HI0 & HX0).
      destruct (FRM c0 F0 n0 HI0) as (FA0 & NA0 & ZF0 & _).
      destruct (HFK (buf + len - 1) ltac:(lia)) as (c1 & F1 & n1 & HI1 & HX1).
      destruct (FRM c1 F1 n1 HI1) as (FA1 & NA1 & _ & ZF1).
      apply AFpZone.zapart_fake.
      + rewrite <- !GzCallInstSAU.gzc_shadow_of_shad. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. clear - ZF0 HX0 FA0. Z.div_mod_to_equations. lia.
      + rewrite <- !GzCallInstSAU.gzc_shadow_of_shad. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8. clear - ZF1 HX1 HL1 FA1 NA1. Z.div_mod_to_equations. lia.
    -  
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK RG). apply gzk_zapart_amem; [| lia].
      unfold amem_rng in AM |- *. destruct AM; [left | right]; lia.
  Qed.

  

  Lemma gzk_staticA : forall (D TICKS : Z) (L : alayout) (RNG RNG' : footprint) (m m' : mem) (st st' : PStateA)
      (d d' : DSA) (LB LBL LBL' : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z)
      (X : Z -> Prop) (buf len : Z),
    cpreI D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B -> 0 <= len ->
    cpostI D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall x, buf <= x < buf + len -> ABase.in_ranges (AMalloc_iface.aci AI) x) ->
    (forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
       (forall (LBs : list ablock) (s : Z), AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs s (shadow_of a))
       \/ (forall mm : mem, ArmStmtSAU.glob_shzSAU mm -> Mem.wr_at psegsI mm (shadow_of a) 1)) ->
    (forall a, X a -> amem_rng a 1) ->
    TrampSysStmt2SAU.buf_asanA m RNG buf len -> TrampSysStmt2SAU.buf_asanA m' RNG' buf len.
  Proof.
    intros D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
           Hpre HL CP HCI HHULL HXA HBA.
    unfold TrampSysStmt2SAU.buf_asanA in HBA |- *.
    destruct HBA as [L0 | (SH & AW & WS & RG)]; [left; exact L0 |].
    destruct (Z.eq_dec len 0) as [L0 | NZ]; [left; exact L0 | right].
    assert (HL1 : 0 < len) by lia.
    destruct Hpre as [_ (XTP & _)].
    destruct CP as ((FPK & _ & _ & _ & _ & _ & AP & _ & _ & _ & _ & _ & GL & _) & _).
    destruct AW as (AM & AN & RLO & RHI & R0 & R1 & RL & RH & SW).
    change (amem_rng buf (len + 8)) in AM. change (shw psegsI m RLO (RHI - RLO)) in SW.
    assert (IS : ABase.AIMG_HI <= SHB) by (vm_compute; discriminate).
    assert (IA : ABase.AIMG_HI mod 64 = 0) by (vm_compute; reflexivity).
    assert (B0 : 0 <= buf) by (unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in AM; destruct AM; lia).
     
    assert (BEND : buf + len <= ABase.AIMG_HI).
    { destruct (HCI (buf + len - 1) ltac:(lia)) as (iv & Hiv & Hr).
      pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia. }
     
    assert (HR : (64 * (buf / 64)) mod 64 = 0 /\ (64 * ((buf + len + 63) / 64)) mod 64 = 0
                 /\ 64 * (buf / 64) <= buf /\ buf + len <= 64 * ((buf + len + 63) / 64)
                 /\ 64 * (buf / 64) < 64 * ((buf + len + 63) / 64)
                 /\ 64 * ((buf + len + 63) / 64) <= ABase.AIMG_HI
                 /\ RLO <= 64 * (buf / 64) /\ 64 * ((buf + len + 63) / 64) <= RHI
                 /\ 0 <= 64 * (buf / 64))
      by (clear - R0 R1 RL RH HL1 BEND IA B0; Z.div_mod_to_equations; lia).
    destruct HR as (QA0 & QA1 & QB0 & QB1 & QB2 & QB3 & QB4 & QB5 & QB6).
     
    pose proof (gzk_shw_sub m RLO RHI (64 * (buf / 64)) (64 * ((buf + len + 63) / 64)) R0 R1 QA0 QA1 QB4 QB2 QB5 SW)
      as SQ.
     
    assert (KEEP : forall x, buf <= x < buf + len -> m' (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))).
    { intros x Hx.
      assert (Hxa : amem_rng x 1) by (unfold amem_rng in AM |- *; destruct AM; [left | right]; lia).
      refine (proj1 (GzCallInstSAU.gzc_apres_clientA AI _ _ _ m m' (shadow_of x) AP _ _ _)).
      - unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in Hxa. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
        change (2 ^ 3) with 8.
        destruct Hxa as [Hxa | Hxa]; Z.div_mod_to_equations; lia.
      - right. right. right. exists x. split; [right; left; exact (HCI x Hx) | apply GzCallInstSAU.gzc_shadow_of_shad].
      - intros [HX | HXS].
        + exact (LayoutA.shadow_apart x 1 (shadow_of x) 1 x Hxa (HXA _ HX) ltac:(lia) ltac:(lia)).
        + rewrite XTP in HXS. pose proof (GzCallInstSAU.gzc_xsys_imgA _ HXS) as XI.
          unfold shadow_of in XI. rewrite Z.shiftr_div_pow2 in XI by lia. change (2 ^ 3) with 8 in XI.
          Z.div_mod_to_equations. lia. }
    

    assert (KW : forall a, 64 * (buf / 64) <= a < 64 * ((buf + len + 63) / 64) ->
              wview psegsI m (Mem.wa (shadow_of a)) <> None -> wview psegsI m' (Mem.wa (shadow_of a)) <> None).
    { intros a Ha HWm.
      assert (Hxa : amem_rng a 1) by (unfold amem_rng; left; lia).
      destruct (HHULL a Ha) as [CLI | WIN].
      - refine (proj2 (GzCallInstSAU.gzc_apres_clientA AI _ _ _ m m' (shadow_of a) AP _ _ _) HWm).
        + unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in Hxa. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8.
          destruct Hxa as [Hxa | Hxa]; Z.div_mod_to_equations; lia.
        + exact (CLI _ _).
        + intros [HX | HXS].
          * exact (LayoutA.shadow_apart a 1 (shadow_of a) 1 a Hxa (HXA _ HX) ltac:(lia) ltac:(lia)).
          * rewrite XTP in HXS. pose proof (GzCallInstSAU.gzc_xsys_imgA _ HXS) as XI.
            unfold shadow_of in XI. rewrite Z.shiftr_div_pow2 in XI by lia. change (2 ^ 3) with 8 in XI.
            Z.div_mod_to_equations. lia.
      - destruct (WIN m' GL) as (_ & _ & WW). specialize (WW 0 ltac:(lia)). rewrite Z.add_0_r in WW. exact WW. }
    assert (HWH : shw psegsI m' (64 * (buf / 64)) (64 * ((buf + len + 63) / 64) - 64 * (buf / 64))).
    { unfold shw in SQ |- *. apply (gzk_wr_at_keep m m' _ _ SQ).
      intros i Hi HWm.
      rewrite (gzk_nshz_al (64 * (buf / 64)) (64 * ((buf + len + 63) / 64) - 64 * (buf / 64))) in Hi
        by (clear - QA0 QA1 QB2; Z.div_mod_to_equations; lia).
      assert (Ha : 64 * (buf / 64) <= 64 * (buf / 64) + 8 * i < 64 * ((buf + len + 63) / 64))
        by (clear - Hi QA0 QA1 QB2; Z.div_mod_to_equations; lia).
      assert (Sa : shadow_of (64 * (buf / 64) + 8 * i) = shadow_of (64 * (buf / 64)) + i).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        clear - QA0 Hi QB6. Z.div_mod_to_equations. lia. }
      rewrite <- Sa in HWm |- *. exact (KW _ Ha HWm). }
    split; [| split; [| split]].
    -  
      destruct SH as (r & Hr & Hu). exists r. split; [exact Hr |].
      apply (gzk_u8ro_same m m' _ _ Hu).
      intros i Hi.
      assert (Hi' : (i < nshz buf len)%nat).
      { unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn in Hi.
        pose proof (nshz_pos buf len B0 HL1). lia. }
      destruct (gzk_shadow_byte buf len i B0 HL1 Hi') as (x & Hx & Ex).
      rewrite <- Ex. exact (KEEP x Hx).
    -  
      split; [exact AM |]. split; [exact AN |].
      exists (64 * (buf / 64)), (64 * ((buf + len + 63) / 64)).
      split; [exact QA0 |]. split; [exact QA1 |]. split; [exact QB0 |]. split; [exact QB1 |].
      exact HWH.
    -  
      unfold CalleeF6a.win_shad_rng in WS |- *.
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK WS).
      apply AFpZone.zapart_low.
      rewrite <- !GzCallInstSAU.gzc_shadow_of_shad. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. clear - QB1 QB3 QA1 HL1 B0. Z.div_mod_to_equations. lia.
    -  
      apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK RG). apply gzk_zapart_amem; [| lia].
      unfold amem_rng in AM |- *. destruct AM; [left | right]; lia.
  Qed.

   
  Hypothesis H_BLK : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3)
      (B n : Z),
    AMalloc_iface.AHEAP AI L RNG s LBs m -> In (GzCallAU.to_ablockS k) LBs ->
    LibBlkMapA.ab3_addr k <= B -> B + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 <= n ->
    TrampSysStmt2SAU.buf_asanA m RNG B n.

  

  Lemma gzk_heapA : forall (D : Z) (L : alayout) (RNG RNG' : footprint) (m m' : mem) (st' : PStateA) (d' : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (sp tp : word) (fc' : bv 32) (lo B : Z)
      (X : Z -> Prop) (buf len : Z) (k : ablk3),
    0 <= len ->
    cpostI D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK) ->
    LibBlkMapA.ab3_addr k <= buf -> buf + len <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    (forall x, buf <= x < buf + len -> ~ X x) ->
    TrampSysStmt2SAU.buf_asanA m' RNG' buf len.
  Proof.
    intros D L RNG RNG' m m' st' d' LB LBL LBL' FK sp tp fc' lo B X buf len k HL CP HIN HK0 HK1 HNX.
    destruct (Z.eq_dec len 0) as [L0 | NZ]; [unfold TrampSysStmt2SAU.buf_asanA; left; exact L0 |].
    destruct CP as ((_ & _ & _ & _ & AH' & _ & _ & _ & _ & _ & KL & _) & _).
    apply (H_BLK L RNG' _ (GzCallAU.gz_blocksA LB LBL' FK) m' k buf len AH'); [| exact HK0 | exact HK1 | exact HL].
    unfold GzCallAU.gz_blocksA in HIN |- *. apply in_app_or in HIN. apply in_or_app.
    destruct HIN as [HIN | HIN]; [left | right; exact HIN].
    apply in_map_iff in HIN. destruct HIN as (k' & Ek & Hk'). rewrite <- Ek. apply in_map.
    apply in_app_or in Hk'. apply in_or_app. destruct Hk' as [Hk' | Hk']; [left; exact Hk' | right].
    destruct (KL k' Hk') as [Hk'' | HX]; [exact Hk'' |].
    exfalso.
    assert (EA : LibBlkMapA.ab3_addr k' = LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_size k' = LibBlkMapA.ab3_size k).
    { unfold GzCallAU.to_ablockS in Ek. inversion Ek. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size.
      split; congruence. }
    apply (HNX buf ltac:(lia)). apply HX. destruct EA as (EA0 & EA1). rewrite EA0, EA1. lia.
  Qed.

  

  Hypothesis H_GAP : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3)
      (b : ablock),
    AMalloc_iface.AHEAP AI L RNG s LBs m -> In (GzCallAU.to_ablockS k) LBs -> In b LBs -> b <> GzCallAU.to_ablockS k ->
    LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k < ABase.ab_addr b
    \/ ABase.ab_addr b + ABase.ab_size b < LibBlkMapA.ab3_addr k.

  

  Theorem gzk_buf_asan_keepA :
    @GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP rc psegsI AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI)
      (GzCallInstSAU.gzc_apresA AI) GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
      GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
      GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
      atraces_okS aresv_okS (GzCallInstSAU.gzc_aclientA AI).
  Proof.
    unfold GzBufAsanKeepAU.GZA_BUF_ASAN_KEEP.
    intros D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
           Hpre HD HL CP HK HHG HNX HXA HBA.
    destruct (Z.eq_dec len 0) as [L0 | NZ]; [unfold TrampSysStmt2SAU.buf_asanA; left; exact L0 |].
    assert (HL1 : 0 < len) by lia.
    pose proof Hpre as [(AH0 & _ & _ & _ & _ & SP6 & _ & _ & PG & _) _].
    unfold TrampSysStmt.sys_pre in SP6. destruct SP6 as (_ & _ & LOD & _). unfold GzCallAU.GZA_PAGE in PG.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof HBA as HBA'. unfold TrampSysStmt2SAU.buf_asanA in HBA'.
    destruct HBA' as [L0 | (_ & AW & _)]; [lia |]. destruct AW as (AM & _).
    change (amem_rng buf (len + 8)) in AM.
    assert (EI : AddrAUS.img_hi = ABase.AIMG_HI) by reflexivity.
    assert (AMX : forall x, buf <= x < buf + len -> (0 <= x < 2147450880) \/ (17594333495296 <= x < 2 ^ 47)).
    { intros x Hx. unfold amem_rng, SHB, LayoutA.HIGHMEM_LO in AM. destruct AM as [AM | AM]; [left | right]; lia. }
     
    assert (BLKB : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) ->
              ABase.AIMG_HI <= ABase.ab_addr b /\ 0 <= ABase.ab_size b /\ ABase.ab_addr b + ABase.ab_size b <= ATOP).
    { intros b Hb. exact (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b AH0 Hb). }
     
    assert (CL : forall x, buf <= x < buf + len ->
              bv_unsigned sp <= x
              \/ (ABase.in_ranges (AMalloc_iface.aci AI) x /\ x < ABase.AIMG_HI)
              \/ ABase.in_block (GzCallAU.gz_blocksA LB LBL FK) x).
    { intros x Hx. destruct (HK x Hx) as (HC & _).
      destruct HC as [H1 | [H2 | [H3 | H4]]].
      - left. lia.
      - right. left. split; [exact H2 |]. destruct H2 as (iv & Hiv & Hr).
        pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). lia.
      - right. right. exact H3.
      - exfalso. destruct H4 as (a' & Ha' & Ex).
        assert (A0 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [Ha' | [(iv & Hiv & Hr) | (c & F & n & Hin & Hr)]].
          - lia.
          - pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv). pose proof (AMalloc_iface.AI_aci_img AI iv Hiv).
            unfold ABase.AIMG_HI in *. lia.
          - destruct (BLKB _ Hin) as (F0 & F1). cbn in F0, F1. unfold ABase.AIMG_HI in *. lia. }
        rewrite <- GzCallInstSAU.gzc_shadow_of_shad in Ex. unfold shadow_of in Ex.
        rewrite Z.shiftr_div_pow2 in Ex by lia. change (2 ^ 3) with 8 in Ex.
        pose proof (AMX x Hx) as AX. unfold SHB in Ex. Z.div_mod_to_equations. lia. }
     
    assert (GAPB : forall x, buf <= x < buf + len -> ~ (ATOP <= x < bv_unsigned sp)).
    { intros x Hx HG. destruct (CL x Hx) as [S | [(C & W) | (b & Hb & Hr)]].
      - lia.
      - unfold ABase.AIMG_HI in *. lia.
      - destruct (BLKB b Hb) as (B1 & B2). unfold ABase.AIMG_HI in *. lia. }
     
    assert (HNB : forall k y, ABase.AIMG_HI <= buf ->
              In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK) -> buf <= y < buf + len ->
              y = LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k \/ y = LibBlkMapA.ab3_addr k - 1 -> False).
    { intros k y BB Hk Hy Hy2.
      destruct (BLKB _ Hk) as (K0 & K1). cbn [ABase.ab_addr ABase.ab_size GzCallAU.to_ablockS] in K0, K1.
      change (snd (fst k)) with (LibBlkMapA.ab3_addr k) in K0, K1.
      change (snd k) with (LibBlkMapA.ab3_size k) in K1.
      destruct (CL y Hy) as [S | [(C & W) | (b & Hb & Hr)]].
      - lia.
      - lia.
      - assert (NE : b <> GzCallAU.to_ablockS k).
        { intros E. subst b. cbn [ABase.ab_addr ABase.ab_size GzCallAU.to_ablockS] in Hr.
          change (snd (fst k)) with (LibBlkMapA.ab3_addr k) in Hr.
          change (snd k) with (LibBlkMapA.ab3_size k) in Hr. lia. }
        destruct (H_GAP _ _ _ _ _ k b AH0 Hk Hb NE); lia. }
    destruct (CL buf ltac:(lia)) as [S0 | [(C0 & W0) | (b0 & Hb0 & Hr0)]].
    -  
      apply (gzk_stackA D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
               Hpre HD HL CP); [| exact HNX | exact HXA | exact HBA].
      intros x Hx. pose proof (AMX x Hx). split; lia.
    -  
      assert (W0' : buf < AddrAUS.img_hi) by (rewrite EI; exact W0).
      destruct (HHG W0') as (BE & HH). rewrite EI in BE.
      apply (gzk_staticA D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
               Hpre HL CP); [| exact HH | exact HXA | exact HBA].
      intros x Hx. destruct (CL x Hx) as [S | [(C & W) | (b & Hb & Hr)]].
      + exfalso. unfold ABase.AIMG_HI in *. lia.
      + exact C.
      + exfalso. destruct (BLKB b Hb) as (B1 & _). lia.
    -  
      destruct (BLKB _ Hb0) as (BB0 & _).
      assert (BB : ABase.AIMG_HI <= buf) by lia.
      destruct b0 as [kd0 A0 n0]. destruct kd0 as [p0 | c0].
      +  
        set (k0 := ((p0, A0), n0) : ablk3).
        assert (Ek0 : GzCallAU.to_ablockS k0 = ABase.mkABlock (ABase.ABHeap p0) A0 n0) by reflexivity.
        rewrite <- Ek0 in Hb0. cbn in Hr0.
        assert (KE : buf + len <= LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0).
        { change (LibBlkMapA.ab3_addr k0) with A0. change (LibBlkMapA.ab3_size k0) with n0.
          destruct (Z_le_gt_dec (buf + len) (A0 + n0)) as [E | E]; [exact E |].
          exfalso. apply (HNB k0 (A0 + n0) BB Hb0); [lia | left; reflexivity]. }
        exact (gzk_heapA D L RNG RNG' m m' st' d' LB LBL LBL' FK sp tp fc' lo B X buf len k0 HL CP Hb0
                 ltac:(change (LibBlkMapA.ab3_addr k0) with A0; lia) KE HNX).
      +  
        apply (gzk_fakeA D TICKS L RNG RNG' m m' st st' d d' LB LBL LBL' FK ra sp tp fc fc' lo B X buf len
                 Hpre HL CP); [| exact HXA | exact HBA].
        destruct (BLKB _ Hb0) as (F0 & F1). cbn in F0, F1, Hr0.
        intros x Hx. destruct (CL x Hx) as [S | [(C & W) | (b & Hb & Hr)]].
        * exfalso. apply (GAPB ATOP); lia.
        * exfalso. lia.
        * destruct b as [kd A n]. destruct kd as [p | c].
          -- exfalso. set (k := ((p, A), n) : ablk3).
             assert (Ek : GzCallAU.to_ablockS k = ABase.mkABlock (ABase.ABHeap p) A n) by reflexivity.
             rewrite <- Ek in Hb. cbn in Hr.
             assert (NE : ABase.mkABlock (ABase.ABFake c0) A0 n0 <> GzCallAU.to_ablockS k)
               by (rewrite Ek; discriminate).
             pose proof (H_GAP _ _ _ _ _ k _ AH0 Hb Hb0 NE) as G.
             change (A + n < A0 \/ A0 + n0 < A) in G.
             destruct G as [G | G].
             ++ lia.
             ++ apply (HNB k (A - 1) BB Hb); [lia | right; reflexivity].
          -- exists c, A, n. split; [exact Hb | exact Hr].
  Qed.
End GzBufAsanKeepInstAU.
