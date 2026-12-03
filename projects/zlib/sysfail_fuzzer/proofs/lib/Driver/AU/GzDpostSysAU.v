(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzDpostSysA.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variables (img_lo img_hi : Z).
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.

  #[local] Abbreviation cpreA :=
    (@GzCallAU.gz_call_preA rc psegsS img_lo img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA
       rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation blocksA := GzCallAU.gz_blocksA.
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation swr_okA := (GzCallAU.gz_swr_okA errno_addrA sys_fpA).
  #[local] Abbreviation SYS_PRE := (GzCallAU.GZA_SYS_PRE psegsS sys_preA sys_cellsA).
  #[local] Abbreviation AHEAP_BELOW := (@GzCallAU.GZA_AHEAP_BELOW rc AHEAPS).
  #[local] Abbreviation APRES_WR := (@GzCallAU.GZA_APRES_WR rc psegsS apresS).
  #[local] Abbreviation AHEAP_SWR := (@GzCallAU.GZA_AHEAP_SWR rc psegsS AHEAPS errno_addrA sys_fpA RATPA).
  #[local] Abbreviation RAUXV_SWR := (@GzCallAU.GZA_RAUXV_SWR rc psegsS AHEAPS rauxv_okA errno_addrA sys_fpA RATPA).
  #[local] Abbreviation SCHED_SWR := (@GzCallAU.GZA_SCHED_SWR rc psegsS AHEAPS sched_rep errno_addrA sys_fpA RATPA).
  #[local] Abbreviation RT_SWR := (@GzCallAU.GZA_RT_SWR rc psegsS AHEAPS errno_addrA sys_fpA RATPA rt_cellsS).
  #[local] Abbreviation GLOB_SWR := (@GzCallAU.GZA_GLOB_SWR rc psegsS AHEAPS errno_addrA sys_fpA RATPA glob_shzS).
  #[local] Abbreviation STKSH_SWR := (@GzCallAU.GZA_STKSH_SWR rc psegsS AHEAPS errno_addrA sys_fpA RATPA).
  #[local] Abbreviation SCHED_T := (GzCallAU.GZA_SCHED_T sched_rep).

  

  Definition gz_swfx_okA (LBs : list ablock) (spk sp : Z) (tp : word) (X : Z -> Prop) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (spk <= fst iv /\ snd iv <= sp)
                      \/ ((exists k : ablk3, In (GzCallAU.to_ablockS k) LBs
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W.

  Lemma swfx_swr_okA : forall LBs lo spk sp tp X W, lo <= spk -> gz_swfx_okA LBs spk sp tp X W -> swr_okA LBs lo sp tp W.
  Proof.
    intros LBs lo spk sp tp X W HL H. unfold gz_swfx_okA in H. unfold GzCallAU.gz_swr_okA.
    induction H as [| iv W' OK _ IH]; constructor; [| exact IH].
    destruct OK as [[O1 O2] | [[O _] | [O | O]]].
    - left; split; lia.
    - right; left; exact O.
    - right; right; left; exact O.
    - right; right; right; exact O.
  Qed.

  Lemma swfx_apres_okA : forall LBs spk sp tp (X : Z -> Prop) W, gz_swfx_okA LBs spk sp tp X W ->
    Forall (fun iv => (spk <= fst iv /\ snd iv <= sp) \/ (forall a, fst iv <= a < snd iv -> X a \/ xsysA tp a)) W.
  Proof.
    intros LBs spk sp tp X W H. unfold gz_swfx_okA in H.
    induction H as [| iv W' OK _ IH]; constructor; [| exact IH].
    destruct OK as [O | [[_ O] | [[_ O] | [O1 O2]]]].
    - left; exact O.
    - right; intros a Ha; left; exact (O a Ha).
    - right; intros a Ha; right; left; exact (O a Ha).
    - right; intros a Ha; right; right; left; lia.
  Qed.

  

  Lemma outside_dropA : forall (W1 W2 : list (Z * Z)) (l h x : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (W1 ++ W2) x -> ~ (l <= x < h) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (W1 ++ (l, h) :: W2) x.
  Proof.
    induction W1 as [| [l1 h1] W1 IH]; intros W2 l h x HO HN.
    - cbn. split; [exact HN | exact HO].
    - cbn in HO |- *. destruct HO as [H1 H2]. split; [exact H1 | exact (IH W2 l h x H2 HN)].
  Qed.

  Lemma munch_dropA : forall (W1 W2 : list (Z * Z)) (l h : Z) (m m' : mem),
    Frame.munch (W1 ++ (l, h) :: W2) m m' ->
    (forall x : word, l <= bv_unsigned x < h -> m' x = m x) ->
    Frame.munch (W1 ++ W2) m m'.
  Proof.
    intros W1 W2 l h m m' MU EQ x HO.
    destruct (Z_le_gt_dec l (bv_unsigned x)) as [HL | HL].
    - destruct (Z_lt_ge_dec (bv_unsigned x) h) as [HH | HH].
      + apply EQ. lia.
      + apply MU. apply outside_dropA; [exact HO | lia].
    - apply MU. apply outside_dropA; [exact HO | lia].
  Qed.

  

  Definition gz_call_post_sysA_stmt : Prop :=
    AHEAP_SWR -> RAUXV_SWR -> SCHED_SWR -> RT_SWR -> GLOB_SWR -> STKSH_SWR -> SCHED_T ->
    SYS_PRE -> AHEAP_BELOW -> APRES_WR ->
    forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B spk : Z) (X : Z -> Prop)
           (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
      cpreA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      lo <= spk <= bv_unsigned sp ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' ->
      gz_swfx_okA (blocksA LB LBL FK) spk (bv_unsigned sp) tp X W ->
      mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      sys_cellsA m' s' -> rw_cells psegsS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
      DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
      DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      cpostA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.

  Lemma gz_call_post_sysA : gz_call_post_sysA_stmt.
  Proof.
    intros AHW RXW SCW RTW GLW SKW SCT L1 AHB APW
      D TICKS L RNG m m' st d d' LB LBL FK ra sp tp fc lo B spk X W s' e' Hpre HK MU WM OK MI' ST' SC' EC'
      HS HE HAN HB H32 HCF.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (PG : ATOP + 4096 <= lo) by exact P9.
    set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by lia.
    assert (BLW : forall b, In b (blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (AHB _ _ _ _ _ _ P1 Hb)))).
    pose proof (swfx_swr_okA _ lo spk spz tp X W ltac:(lia) OK) as WO.
    destruct (SKW L RNG _ _ m m' lo spz W tp D P13 P14 P1 X1 P9 S47 LD MU WM WO) as [E1 E2].
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [rewrite HB; exact P3 | rewrite HB, HAN; exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [exact (RXW L RNG _ _ m m' lo spz W tp B P4 P1 X1 P9 S47 P5 MU WM WO)|].
    split; [exact (AHW L RNG _ _ m m' lo spz W tp P1 X1 P9 S47 MU WM WO)|].
    split; [rewrite HB; exact P2|].
    split.
    { apply (APW _ spk spz _ W m m'); [lia | exact BLW | exact MU | exact WM |].
      exact (swfx_apres_okA (blocksA LB LBL FK) spk spz tp X W OK). }
    split; [rewrite HS; exact SC'|].
    split; [rewrite HE; exact EC'|].
    split; [exact (SCT m' d d' (SCW L RNG _ _ m m' lo spz W tp d P8 P1 X1 P9 S47 MU WM WO) H32 HAN HCF)|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact (RTW L RNG _ _ m m' lo spz W tp P11 P1 X1 P9 S47 MU WM WO)|].
    split; [exact (GLW L RNG _ _ m m' lo spz W tp P12 P1 X1 P9 S47 MU WM WO)|].
    exact (conj E1 E2).
  Qed.
End GzDpostSysA.
