(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzStateAU GzStateRebuildAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzStateKeepAU GzFreeListSAU GzEntryKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma implMDA_prefixA : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
  ExecF.evtF psegsAUS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

 
Lemma zexit_blocksA : forall (d : DSA) (X : list (N * (aptrA * Z))) (l : list ZHooksD.zev),
  ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                      (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) l)
    (DState.sd_blocks d X) = DState.sd_blocks d X.
Proof.
  intros d X l. unfold ZliftSKitP.zexit. destruct d. cbn.
  match goal with |- context [DslZlibS.zt_set_sys ?t _] => destruct t end. reflexivity.
Qed.

 
Lemma blk_lookup_notinA : forall (b : N) (bl : list (N * (aptrA * Z))),
  ~ In b (map fst bl) -> ZHooksD.blk_lookup b bl = None.
Proof.
  intros b bl. induction bl as [|[j e] bl IH]; intros NI; cbn [ZHooksD.blk_lookup]; [reflexivity|].
  destruct (N.eqb_spec j b) as [E|NE]; [exfalso; apply NI; cbn [map fst]; left; exact E|].
  apply IH. intros H. apply NI. cbn [map fst]. right. exact H.
Qed.

Lemma blk_lookup_remove_noneA : forall (b : N) (bl : list (N * (aptrA * Z))),
  List.NoDup (map fst bl) -> ZHooksD.blk_lookup b (ZHooksD.blk_remove b bl) = None.
Proof.
  intros b bl. induction bl as [|[i e] bl IH]; intros ND; cbn [ZHooksD.blk_remove]; [reflexivity|].
  cbn [map fst] in ND. inversion ND as [|x l NI ND' E]; subst.
  destruct (N.eqb_spec i b) as [E|NE].
  - subst i. exact (blk_lookup_notinA b bl NI).
  - cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec i b) as [E|_]; [contradiction|]. exact (IH ND').
Qed.

Lemma Forall_blk_removeA : forall (P : N * (aptrA * Z) -> Prop) (b : N) (bl : list (N * (aptrA * Z))),
  Forall P bl -> Forall P (ZHooksD.blk_remove b bl).
Proof.
  intros P b bl H. induction H as [|[i e] l Hx Hl IH]; cbn [ZHooksD.blk_remove]; [constructor|].
  destruct (i =? b)%N; [exact Hl| constructor; [exact Hx| exact IH]].
Qed.

 
Lemma outside_ForallA : forall (W : list (Z * Z)) (x : Z),
  Forall (fun iv => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  intros W x H. induction H as [|[l h] W' Hx _ IH]; cbn [outside]; [exact I|]. split; [exact Hx | exact IH].
Qed.

Section GzFreeRouteKitAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.

   
  Lemma gz_stw_keep_munchA : forall (m m' : mem) (Lm : N -> option ablk3) p g (LBs : list ablk3) lo sp
      (W : list (Z * Z)),
    munch W m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ (forall a, fst iv <= a < snd iv -> GzStateP.gz_state_w p a)) W ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP -> ATOP <= lo ->
    GzStateRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm p g LBs lo sp W MU FW HIH HB Hap RV HP0 HPB LOA.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              0 <= a < ATOP /\ (a < p \/ p + 248 <= a)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). lia. }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (OUT : forall x, x < lo -> ~ GzStateP.gz_state_w p x -> outside W x).
    { intros x Hx NW. apply outside_ForallA. revert FW. apply Forall_impl.
      intros [l h] [H|H]; cbn [fst snd] in H |- *; [lia|]. intros Hr. exact (NW (H x Hr)). }
     
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. apply MU. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      apply OUT; [Z.div_mod_to_equations; lia|]. unfold GzStateP.gz_state_w. Z.div_mod_to_equations. lia. }
    split; [| split].
    - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. apply OUT; [lia | exact Hw].
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        apply OUT; [lia | exact Hw].
    - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

  

  Lemma gz_free_m3A : forall (D T K : Z) (L : alayout) (RNG RNG' : footprint) (st st' : PStateA) (m m2 m3 : mem)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (b : N) (pm : aptrA) (ma nm : Z) (cs fr : list cell),
    0 <= K <= D ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    b <> gz_self g ->
    bmapA (DState.d_blocks d) LBL b = Some (pm, ma, nm) ->
    GzStateRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m2 ->
    Z.of_nat (cells_size cs) = 248 -> Z.of_nat (cells_size fr) = K ->
    rw_cells psegsAUS m2 p cs -> rw_cells psegsAUS m2 (bv_unsigned sp + - K) fr ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AFpZone.fpk L RNG RNG' ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK))
      (bv_unsigned sp - K) m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK)) m3 ->
    ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK)
      = GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK
    /\ (exists ks, bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMapA.lremA b (DState.d_blocks d) LBL)
                     (gz_self g) = Some ks
                   /\ bmapA (DState.d_blocks d) LBL (gz_self g) = Some ks
                   /\ LibBlkMapA.ab3_addr ks = p /\ 248 <= LibBlkMapA.ab3_size ks)
    /\ rw_cells psegsAUS m3 p cs /\ rw_cells psegsAUS m3 (bv_unsigned sp + - K) fr
    /\ gz_blkA m3 p /\ gz_fpA RNG' p
    /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ (forall a, p <= a < p + 248 ->
          m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
          /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
  Proof.
    intros D T K L RNG RNG' st st' m m2 m3 d LB LBL FK ra sp tp fc lo B p g b pm ma nm cs fr
      KD Hrep HIH Hpre Hbne Hkm K1 SZC SZF Hc2 FR2 HA2 FPK HPR HA3.
    assert (EN : mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
               /\ lo + K <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - D
               /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
               /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
               /\ (p + 248 <= bv_unsigned sp - K \/ bv_unsigned sp <= p)
               /\ (0 <= p /\ p + 248 <= ATOP)
               /\ (forall k, In k (LB ++ LBL) ->
                     0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                     /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP))
      by (eapply GzEntryKitAU.gz_entryA with (D := D) (K := K); eassumption).
    destruct EN as (MI & ST & LOK & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & BLK).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
     
    pose proof (GzFreeListSAU.lb_remove_lremS (DState.d_blocks d) LBL b (pm, ma, nm) LB FK P2 Hkm
                  (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA2)) as ELB.
    cbn [fst] in ELB. rewrite ELB in HPR, HA3.
     
    pose proof Hs as Hs0. destruct Hs0 as (ks & Hks & Hka & Hkz).
    assert (NEB : gz_self g <> b) by (intros E; apply Hbne; symmetry; exact E).
    pose proof (LibBlkMapA.bmapA_rem b (DState.d_blocks d) LBL (gz_self g) P3 NEB P2) as Hks'. rewrite Hks in Hks'.
    assert (INS : In ks LBL) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hks).
    assert (INS' : In ks (LibBlkMapA.lremA b (DState.d_blocks d) LBL)) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hks').
    assert (INBs : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS).
    assert (INBs' : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS').
    destruct (L4 _ _ _ _ _ ks HA3 INBs') as (R1 & R2).
    destruct ks as [[pk Ak] nk]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Hka, Hkz, R1, R2.
    subst Ak.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p nk)).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG' p nk p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG' (shadow_of p) (Z.of_nat (nshz p nk)) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
     
    destruct BLK as (AL & SZ & RV).
    destruct K1 as (_ & KSH & _).
     
    assert (PB : forall a, p <= a < p + 248 ->
              m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
              /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
    { intros a Ha.
      destruct (GzFreeStepSAU.gz_pres_blockA AI L RNG _ _ m2 _ _ m2 m3 (GzCallAU.to_ablockS (pk, p, nk)) a
                  HA2 INBs INBs' HPR ltac:(cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd]; lia))
        as (E1 & W1).
      split; [exact E1|]. split; [| exact W1].
      rewrite (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk p nk a HA2 HA3 INBs INBs'
                 ltac:(lia)).
      apply KSH. left. exact Ha. }
    split; [exact ELB|].
    split; [exists (pk, p, nk); split; [exact Hks'|]; split; [exact Hks|]; split; [reflexivity| exact Hkz]|].
    split.
    { apply (GzStateKeepAU.rw_cells_agree_wkA m2 m3 p cs Hc2).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZC in Ha. exact (proj2 (proj2 (PB a Ha)) Hw).
      - intros a Ha. rewrite SZC in Ha. exact (proj1 (PB a Ha)). }
    assert (PS : forall a, bv_unsigned sp - K <= a < bv_unsigned sp ->
              m3 (wa a) = m2 (wa a) /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
    { intros a Ha. unfold AMalloc_iface.aheap_pres in HPR. apply HPR; [lia|].
      unfold AMalloc_iface.aclient_addr. left. lia. }
    split.
    { apply (GzStateKeepAU.rw_cells_agree_wkA m2 m3 _ fr FR2).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZF in Ha. exact (proj2 (PS a ltac:(lia)) Hw).
      - intros a Ha. rewrite SZF in Ha. exact (proj1 (PS a ltac:(lia))). }
    split.
    { split; [exact AL|]. split; [| exact RV].
      apply (GzStateAU.shz0_agreeA psegsAUS m m3 p 248 HP0 ltac:(lia) SZ). intros x Hx. exact (proj1 (proj2 (PB x Hx))). }
    split; [exact (conj R1 R2)|].
    split; [exact (AFpZone.rng_fpk L RNG RNG' _ _ FPK FSTK (AFpZone.zapart_atop L _ _ LOA))|].
    split; [| exact PB].
    apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK FIMG). apply AFpZone.zapart_img. unfold ABase.AIMG_HI. lia.
  Qed.

   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis K_RAUXV : GzCallAU.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallAU.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallAU.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallAU.GZA_ERRNO_KEEP psegsAUS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallAU.GZA_RT_HEAP AHEAPS rt_cellsS.
  Hypothesis K_GLOB : GzCallAU.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallAU.GZA_STKSH_KEEP rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallAU.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
   
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.

  

  Lemma gz_free_callpostA : forall (D T K : Z) (L : alayout) (RNG RNG' : footprint) (m m2 m3 m' : mem)
      (st st' : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32)
      (lo B : Z) (X : Z -> Prop) (W1 W3 : list (Z * Z)) (b : N) (pm : aptrA) (ma nm : Z),
    0 <= K <= D ->
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    bmapA (DState.d_blocks d) LBL b = Some (pm, ma, nm) ->
    (forall a, ma <= a < ma + nm -> X a) ->
    munch W1 m m2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
    GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) W1 ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W1 ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AFpZone.fpk L RNG RNG' ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK))
      (bv_unsigned sp - K) m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) m3 ->
    munch W3 m3 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m' ->
    GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) lo (bv_unsigned sp) W3 ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W3 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st'
      (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) m'
      (LibBlkMapA.lremA b (DState.d_blocks d) LBL) fc B RNG'.
  Proof.
    intros D T K L RNG RNG' m m2 m3 m' st st' d LB LBL FK ra sp tp fc lo B X W1 W3 b pm ma nm
      KD Hpre Hkm HXB MU1 WM1 WOK1 WX1 HA2 FPK HPR HA3 MU3 WM3 WOK3 WX3 MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    assert (HBD : forall b0, In b0 (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b0 + ABase.ab_size b0 <= ATOP)
      by (intros b0 Hb0; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb0)))).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hkm) as INm.
    assert (INBm : In (GzCallAU.to_ablockS (pm, ma, nm)) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    pose proof (A_BRIDGE _ _ (fun _ : Z => False) m2 m3 HPR) as CLI.
     
    pose proof (W_RAUXV L RNG _ _ m m2 lo (bv_unsigned sp) W1 B P4 P1 P9 S47 P5 MU1 WM1 WOK1) as R2.
    assert (SPB : bv_unsigned sp - K <= B) by lia.
    pose proof (K_RAUXV _ _ m2 m3 B R2 CLI SPB) as R3.
    pose proof (W_RAUXV L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 B R3 HA3 P9 S47 P5 MU3 WM3 WOK3) as R4.
    pose proof (W_SYS L RNG _ _ m m2 lo (bv_unsigned sp) W1 _ SC P1 P9 S47 MU1 WM1 WOK1) as S2.
    pose proof (K_SYS _ _ m2 m3 _ S2 CLI) as S3.
    pose proof (W_SYS L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 _ S3 HA3 P9 S47 MU3 WM3 WOK3) as S4.
    pose proof (W_ERRNO L RNG _ _ m m2 lo (bv_unsigned sp) W1 tp _ (L2 _ _ _ _ _ P7) P1 P9 S47 X1 MU1 WM1 WOK1) as E2.
    pose proof (K_ERRNO _ _ m2 m3 tp _ E2 CLI X1) as E3.
    pose proof (W_ERRNO L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 tp _ E3 HA3 P9 S47 X1 MU3 WM3 WOK3) as E4.
    pose proof (W_SCHED L RNG _ _ m m2 lo (bv_unsigned sp) W1 d P8 P1 P9 S47 MU1 WM1 WOK1) as D2.
    pose proof (K_SCHED _ _ m2 m3 d D2 CLI) as D3.
    pose proof (W_SCHED L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 d D3 HA3 P9 S47 MU3 WM3 WOK3) as D4.
    pose proof (W_RT L RNG _ _ m m2 lo (bv_unsigned sp) W1 P11 P1 P9 S47 MU1 WM1 WOK1) as T2.
    pose proof (K_RT L L RNG RNG' _ _ _ _ m2 m3 HA2 HA3 T2) as T3.
    pose proof (W_RT L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 T3 HA3 P9 S47 MU3 WM3 WOK3) as T4.
    pose proof (W_GLOB L RNG _ _ m m2 lo (bv_unsigned sp) W1 P12 P1 P9 S47 MU1 WM1 WOK1) as G2.
    pose proof (K_GLOB _ _ m2 m3 G2 CLI) as G3.
    pose proof (W_GLOB L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 G3 HA3 P9 S47 MU3 WM3 WOK3) as G4.
    destruct (W_STKSH L RNG _ _ m m2 lo (bv_unsigned sp) W1 D P13 P14 P1 P9 S47 LD MU1 WM1 WOK1) as (K1a & K1b).
    assert (ASD : ATOP <= bv_unsigned sp - D) by lia.
    destruct (K_STKSH _ _ m2 m3 (bv_unsigned sp) D K1a K1b CLI ASD S47) as (K2a & K2b).
    destruct (W_STKSH L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 D K2a K2b HA3 P9 S47 LD MU3 WM3 WOK3) as (K3a & K3b).
    pose proof (W_AHEAP L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 HA3 P9 S47 MU3 WM3 WOK3) as H4.
    assert (ET : forall Y, DState.d_t (DState.sd_blocks d Y) = DState.d_t d) by (intros Y; destruct d; reflexivity).
    assert (EBk : forall Y, DState.d_blocks (DState.sd_blocks d Y) = Y) by (intros Y; destruct d; reflexivity).
    assert (EN : forall Y, DState.d_alloc_n (DState.sd_blocks d Y) = DState.d_alloc_n d)
      by (intros Y; destruct d; reflexivity).
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA. rewrite ?ET, ?EBk, ?EN.
    split; [| split; [exact X4 | split]].
    - split; [exact FPK|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact R4|]. split; [exact H4|].
      split; [exact (LibBlkMapA.lbl_relA_rem b _ _ P2)|].
      split.
      { apply (A_TRANS _ _ _ m m2 m').
        - apply (W_APRES _ lo (bv_unsigned sp) _ W1 m m2 LA HBD MU1 WM1). revert WX1. apply Forall_impl.
          intros iv [H|H]; [left; exact H| right; intros a Ha; left; exact (H a Ha)].
        - apply (A_TRANS _ _ _ m2 m3 m').
          + apply (A_DROP L RNG _ _ m2 pm ma nm _ _ m2 m3 HA2 INBm).
            * intros a Ha. left. exact (HXB a Ha).
            * eapply A_MONO; [eapply A_BRIDGE; exact HPR| lia| intros a H; exact H].
          + apply (W_APRES _ lo (bv_unsigned sp) _ W3 m3 m' LA HBD MU3 WM3). revert WX3. apply Forall_impl.
            intros iv [H|H]; [left; exact H| right; intros a Ha; left; exact (H a Ha)]. }
      split; [exact S4|]. split; [exact E4|]. split; [exact (S_BLOCKS m' d _ D4)|].
      split.
      { intros k Hk. pose proof (LibBlkMapA.lremA_perm b _ _ _ P2 Hkm) as PM.
        destruct (Permutation.Permutation_in k (Permutation.Permutation_sym PM) Hk) as [E|Hin]; [| left; exact Hin].
        right. subst k. intros a Ha. exact (HXB a Ha). }
      split; [exact T4|]. split; [exact G4|]. split; [exact K3a| exact K3b].
    - rewrite <- LibBlkMapA.bremA_remove. apply LibBlkMapA.NoDup_bremA. exact P3.
    - destruct X11 as (I1 & I2). split; [exact (Forall_blk_removeA _ b _ I1)|].
      rewrite <- LibBlkMapA.bremA_remove. apply LibBlkMapA.NoDup_bremA. exact I2.
  Qed.

  

  Lemma gz_free_keepA : forall (L : alayout) (RNG RNG' : footprint) (st st' : PStateA) (m m2 m3 m' : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (spk p : Z) (g g' : gzst) (b : N),
    (forall b0, In b0 (GzStateBlkA.gz_ownedA g') -> b0 <> b /\ In b0 (GzStateBlkA.gz_ownedA g)) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    GzStateRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI)
      (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) spk m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) m3 ->
    (forall a, p <= a < p + 248 ->
       m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)) ->
    GzStateRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m3 m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m' ->
    GzStateKeepAU.gz_wkeepA
      (fun a => p <= a < p + 248
                \/ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g') a)
      m m'
    /\ GzStateRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g' m m'.
  Proof.
    intros L RNG RNG' st st' m m2 m3 m' d LB LBL FK spk p g g' b
      OWN P2 P3 (K1a & K1s & K1f) WM1 HA2 HPR HA3 PB (K3a & K3s & K3f) WM3.
    assert (OW : forall b0 k, In b0 (GzStateBlkA.gz_ownedA g') ->
              bmapA (DState.d_blocks d) LBL b0 = Some k ->
              In b0 (GzStateBlkA.gz_ownedA g)
              /\ m3 (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m2 (wa (shadow_of (LibBlkMapA.ab3_addr k)))
              /\ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                    m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m2 (wa (shadow_of a))
                    /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None))).
    { intros b0 k Hb0 Hk.
      destruct (OWN b0 Hb0) as (NEb & OSb).
      pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk) as INk.
      pose proof (LibBlkMapA.bmapA_rem b (DState.d_blocks d) LBL b0 P3 NEb P2) as Hk'. rewrite Hk in Hk'.
      pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk') as INk'.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INk).
      assert (INB' : In (GzCallAU.to_ablockS k)
                       (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INk').
      destruct k as [[pk Ak] nk]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd].
      destruct (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 INB) as (N1 & _). cbn [fst snd] in N1.
      split; [exact OSb|]. split.
      - apply (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk Ak nk Ak HA2 HA3 INB INB'). lia.
      - intros a Hr.
        destruct (GzFreeStepSAU.gz_pres_blockA AI L RNG _ _ m2 _ _ m2 m3 (GzCallAU.to_ablockS (pk, Ak, nk)) a
                    HA2 INB INB' HPR ltac:(cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd]; lia))
          as (E1 & W1).
        split; [exact E1|]. split; [| exact W1].
        exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk Ak nk a HA2 HA3 INB INB' Hr). }
    split.
    - intros a [Hp|(b0 & k & Hb0 & Hk & Hr)] Hw.
      + apply WM3. apply (proj2 (proj2 (PB a Hp))). apply WM1. exact Hw.
      + destruct (OW b0 k Hb0 Hk) as (_ & _ & OA). apply WM3. apply (proj2 (proj2 (OA a Hr))). apply WM1. exact Hw.
    - split; [| split].
      + intros a [Hp|(b0 & k & Hb0 & Hk & Hr)] Hw.
        * rewrite (K3a a (or_introl Hp) Hw), (proj1 (PB a Hp)). exact (K1a a (or_introl Hp) Hw).
        * destruct (OW b0 k Hb0 Hk) as (OSb & _ & OA).
          assert (GF : GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g) a)
            by (exists b0, k; split; [exact OSb|]; split; [exact Hk| exact Hr]).
          rewrite (K3a a (or_intror GF) Hw), (proj1 (OA a Hr)). exact (K1a a (or_intror GF) Hw).
      + intros a [Hp|(b0 & k & Hb0 & Hk & Hr)].
        * rewrite (K3s a (or_introl Hp)). exact (proj1 (proj2 (PB a Hp))).
        * destruct (OW b0 k Hb0 Hk) as (OSb & _ & OA).
          assert (GF : GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g) a)
            by (exists b0, k; split; [exact OSb|]; split; [exact Hk| exact Hr]).
          rewrite (K3s a (or_intror GF)), (proj1 (proj2 (OA a Hr))). exact (K1s a (or_intror GF)).
      + intros b0 k Hb0 Hk. destruct (OW b0 k Hb0 Hk) as (OSb & OF & _).
        rewrite (K3f b0 k OSb Hk), OF. exact (K1f b0 k OSb Hk).
  Qed.
End GzFreeRouteKitAU.
