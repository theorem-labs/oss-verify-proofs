(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzReadSkipNx LibBlkMapA GzStateBlkA GzReadRunL GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcSkipS GzUngetcSkipS2 GzUngetcSkipP
  GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzDpostSeqAU RoLitSAU GzStateAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU GzSkipInvAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipCursorAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section SkipLoopPf.
  Context {rc : runConstT}.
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
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU : Z.
  Variable LOCPS : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).
  #[local] Abbreviation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Abbreviation DSK := (Z.max GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU).
  #[local] Abbreviation TSK := (6 + GzReadPW2.GZFETCH_TICKS_W).
  #[local] Abbreviation zlA m d := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m d).
   
  #[local] Abbreviation entryA :=
    (@sk_entryA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS
       aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS).
  #[local] Abbreviation coreA :=
    (@sk_coreA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS
       gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS).

   
  Hypothesis L_SYSPRE : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L_ERRNOCELL : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis P_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_OFFL : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis A_BLKEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis A_ABOVE : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  Hypothesis A_PTRND : GzFpKeepSAU.GZA_AHEAP_PTR_NODUP AHEAPS.
  Hypothesis DF0 : 0 < GZFETCH_DEPTH_SAU.
   
  Hypothesis PRE : forall S : skip_siteA,
    @sk_pre_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S.
  Hypothesis RSH : @GzSkipRepAU.rep_skip_haveA_stmt rc gz_defrep gz_infrep.
  Hypothesis RET : @GzSkipRepAU.rep_eof_tailA_stmt rc gz_defrep gz_infrep.
  Hypothesis FETCHT : forall S : skip_siteA,
    ltac:(with_layout (@sk_fetch_turn_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU
      LOCPS S)).
  Hypothesis EOFT : forall S : skip_siteA,
    @sk_eofmsg_turn_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU
      LOCPS S.

   
   
   
   
  Lemma sk_post_weakenA : forall (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem)
      (LBL' : list ablk3) (fc' : bv 32) (B : Z) (RNG' : footprint),
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' -> (forall a, X a -> X' a) ->
    call_postA D sp tp L RNG LB LBL FK X' lo m st' d' m' LBL' fc' B RNG'.
  Proof using A_MONO.
    intros D sp tp L RNG LB LBL FK X X' lo m st' d' m' LBL' fc' B RNG' Hpost HX.
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    unfold GzCallAU.gz_dpostA.
    split; [exact FPK|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact RX2|]. split; [exact AH2|].
    split; [exact LR2|].
    split.
    { apply (A_MONO _ _ _ _ _ m m' AP2); [lia|]. intros a [Ha | Ha]; [left; exact (HX a Ha) | right; exact Ha]. }
    split; [exact SC2|]. split; [exact EC2|]. split; [exact SR2|].
    split; [intros k Hk; destruct (KP2 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HX a (H a Ha))]|].
    split; [exact RT2|]. split; [exact GL2|]. exact (conj SZ2 SW2).
  Qed.

   
  Lemma sk_uspA : forall (FS SP lo D : Z), nrl_geoA FS SP lo -> 0 <= lo -> SP + - FS <= 2 ^ 64 -> 0 < D ->
    lo <= bv_unsigned (wz (SP - FS)) - D -> bv_unsigned (wz (SP - FS)) = SP - FS.
  Proof.
    intros FS SP lo D (LO & S16 & SPH & HM & IL) L0 HI D0 LD. unfold HIGHMEM_LO in HM.
    rewrite Z_to_bv_unsigned in *. unfold bv_wrap, bv_modulus in *. change (Z.of_N 64) with 64 in *.
    assert (LT : SP - FS < 2 ^ 64).
    { destruct (Z.eq_dec (SP - FS) (2 ^ 64)) as [E|E]; [| lia].
      rewrite E, Z_mod_same_full in LD. lia. }
    apply Z.mod_small. lia.
  Qed.

   
  Lemma sk_x0_listedA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m m0 : mem) (d0 : DSA) (p : Z) (g0 : gzst) (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    repA m0 (bmapA (DState.d_blocks d0) LBL) p g0 ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d0) LBL) g0 (LB ++ LBL) ->
    skX0A d0 LBL p g0 a ->
    exists k, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
              /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof.
    intros L RNG s LB LBL FK m m0 d0 p g0 a HA REP HEAP [[Hs | (b & k & Hb & _ & Lk & Hk)] | []].
    - destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k & Lk & Ak & Sk) & _).
      destruct HEAP as (_ & HB & _).
      assert (SELF : In (gz_self g0) (gz_blks g0)) by (unfold gz_blks; left; reflexivity).
      destruct (HB _ SELF) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [| lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Ik'.
    - destruct HEAP as (_ & HB & _). destruct (HB _ Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [| exact Hk].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Ik'.
  Qed.

   
  Lemma sk_x0_locA : forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock)
      (m m0 : mem) (d0 : DSA) (p : Z) (g0 : gzst),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m ->
    repA m0 (bmapA (DState.d_blocks d0) LBL) p g0 ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d0) LBL) g0 (LB ++ LBL) ->
    forall a, GzCallAU.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a -> ~ skX0A d0 LBL p g0 a.
  Proof using A_OFFL.
    intros L RNG s LB LBL FK m m0 d0 p g0 HA REP HEAP a Ha HX.
    destruct (sk_x0_listedA L RNG s LB LBL FK m m0 d0 p g0 a HA REP HEAP HX) as (k & Ik & Hk).
    apply (A_OFFL L RNG s _ m (GzCallAU.to_ablockS k) a HA Ik); [| exact Ha].
    unfold GzCallAU.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hk. exact Hk.
  Qed.

  

  Lemma sk_storeA : forall (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word)
      (fc0 : bv 32) (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst)
      (W : list (Z * Z)) (m' : mem),
    entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
    coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st d m LBL1 fc RNG1 g ->
    DState.d_alloc_n d < 2 ^ 31 ->
    Forall (fun iv => p <= fst iv /\ snd iv <= p + 248) W ->
    Frame.munch W m m' -> sk_st_postA (ss_fs S) m m' SP lo fr ->
    call_postA DSK (wz (SP - ss_fs S)) tp L RNG LB LBL FK (skX0A d0 LBL p g0) lo m0 st d m' LBL1 fc B RNG1
    /\ sk_midA (ss_fs S) m' RNG1 SP lo fr /\ lpinA m' tp.
  Proof using A_LIST A_MONO A_OFFL A_TRANS DF0 L3 L_ERRNOCELL L_SYSPRE P_APRES P_XSYS PRE W_AHEAP W_APRES W_ERRNO
              W_GLOB W_RAUXV W_RT W_SCHED W_STKSH W_SYS.
    intros S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g W m'
      ENT CORE HAL WIN MU STP.
    pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
    pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                        & F2S & MID & BLK & FPA & PIN).
    destruct STP as (FR' & MI' & STK' & WM).
    pose proof PRE0 as ((AH0 & _) & (X1 & _ & X3 & _)).
    pose proof (Z.le_max_l GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU) as DMX.
     
    assert (CP : call_preA DSK 0 L RNG1 m st d LB LBL1 FK raC (wz (SP - ss_fs S)) tp fc lo B).
    { apply (PRE S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g DSK 0 raC ENT CORE);
        [split; lia | exact X3 | lia]. }
    pose proof CP as ((_ & _ & _ & _ & _ & P6 & _) & _).
    destruct (L_SYSPRE _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof MID as (_ & (S0 & S1 & _) & _ & GEO & FPR).
    pose proof (sk_uspA (ss_fs S) SP lo DSK GEO S0 S1 ltac:(lia) LD) as USP.
     
    assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL1 FK) (bv_unsigned (wz (SP - ss_fs S)))
                    (bv_unsigned (wz (SP - ss_fs S))) (skX0A d0 LBL p g0) W).
    { destruct REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k & Lk & Ak & Sk) & _).
      destruct HEAP as (_ & HB & _).
      assert (SELFg : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HB _ SELFg) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      unfold GzDpostSeqAU.gz_wfx_okA. eapply Forall_impl; [| exact WIN].
      intros [l h] (Hl & Hh). cbn [fst snd] in *. right. split.
      - exists k. split; [| lia]. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Ik'.
      - intros a Ha. left. left. lia. }
    pose proof (@GzDpostSeqAU.gz_call_post_wrA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                  rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                  aresv_okS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L_SYSPRE L_ERRNOCELL W_SYS W_ERRNO
                  DSK 0 L RNG1 m m' st d LB LBL1 FK raC (wz (SP - ss_fs S)) tp fc lo B
                  (bv_unsigned (wz (SP - ss_fs S))) (skX0A d0 LBL p g0) W CP) as WR.
    destruct GEO as (LO & S16 & SPH & HM & IL).
    specialize (WR ltac:(rewrite USP; lia) MU WM WFX MI' ltac:(rewrite USP; exact STK')).
     
    pose proof (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST
                  DSK (wz (SP - ss_fs S)) tp L RNG RNG1 RNG1 LB LBL LBL1 LBL1 FK (skX0A d0 LBL p g0) (skX0A d0 LBL p g0)
                  lo B m0 m m' st st d d fc fc POST WR) as TR.
    pose proof (sk_post_weakenA _ _ _ _ _ _ _ _ _ (skX0A d0 LBL p g0) _ _ _ _ _ _ _ _ _ TR
                  (fun a H => match H with or_introl H1 => H1 | or_intror H2 => H2 end)) as POST'.
    split; [exact POST'|].
    split.
    { destruct MID as (_ & _ & _ & GEO' & FPR'). exact (conj FR' (conj STK' (conj MI' (conj GEO' FPR')))). }
     
    exact (@GzDpostSeqAU.gz_call_post_pinA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
             sys_fpA RATPA rt_cellsS glob_shzS LOCPS P_APRES P_XSYS
             DSK (wz (SP - ss_fs S)) tp L RNG1 RNG1 LB LBL1 LBL1 FK (skX0A d0 LBL p g0) lo B m m' st d fc X1 PIN WR
             (fun a Ha => sk_x0_locA L RNG _ LB LBL FK m0 m0 d0 p g0 AH0 REP0 HEAP0 a ltac:(rewrite <- X1; exact Ha))).
  Qed.

   
   
   
  #[local] Abbreviation postA :=
    (@skip_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS
       gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS).

  Lemma sk_exitA : forall (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word)
      (fc0 : bv 32) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint)
      (g' : gzst),
    entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
    call_postA DSK (wz (SP - ss_fs S)) tp L RNG LB LBL FK (skX0A d0 LBL p g0) lo m0 st' d' m' LBL' fc' B RNG' ->
    GzCallAU.gz_bkeepA d0 d' LBL (skX0A d0 LBL p g0) ->
    GzCallAU.gz_lkeepA d0 d' LBL LBL' ->
    GzReadSAUW2.blk_mkeepA g0 g' (bmapA (DState.d_blocks d0) LBL) (bmapA (DState.d_blocks d') LBL') ->
    gz_self g' = gz_self g0 ->
    (forall b, In b (gz_blks g') -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d' ->
    repA m' (bmapA (DState.d_blocks d') LBL') p g' ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g' (LB ++ LBL') ->
    GzUngetcInvP.INV g' -> GzBoundS.gz_lowU g' -> gz_pos g' + gz_skip g' <= gz_pos g0 + gz_skip g0 ->
    GzReadSAUW2.rd_f2sA g' d' ->
    sk_midA (ss_fs S) m' RNG' SP lo fr -> gz_blkA m' p -> gz_fpA RNG' p -> lpinA m' tp ->
    DState.d_alloc_n d' <= DState.d_alloc_n d0 + 6 ->
    postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st' d' m' LBL' fc' RNG' g'.
  Proof using A_BLKEQ A_PTRND.
    intros S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st' d' m' LBL' fc' RNG' g'
      ENT POST BK LK MK SELF NEW S32 CFG AL REP HEAP INV LOW PS F2S MID BLK FPA PIN AL6.
    pose proof ENT as (_ & _ & _ & _ & PRE0 & _).
    pose proof PRE0 as ((_ & LR0 & ND0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS0 & _)).
    pose proof POST as ((_ & _ & _ & _ & AH' & LR' & _ & _ & _ & _ & LV & _) & _ & ND' & _).
    unfold skip_postA, accA.
    split.
    { split; [exact POST|]. split; [exact LK|]. split; [exact MK|].
      split; [| split; [exact S32|]; split; [exact CFG| exact AL]].
      intros a Ha.
      destruct (GzFpKeepSAU.fpk_a_of AHEAPS A_BLKEQ A_PTRND L RNG' _ d0 d' LB LBL LBL' FK m' p g0 g'
                  (skX0A d0 LBL p g0) AH' LR0 ND0 LR' ND' LV BK IDS0 SELF NEW a Ha) as [H | [[H | []] | H]].
      - left. exact H.
      - left. exact H.
      - right. exact H. }
    split; [exact REP|]. split; [exact HEAP|]. split; [exact INV|]. split; [exact LOW|]. split; [exact PS|].
    split; [exact F2S|]. split; [exact MID|]. split; [exact BLK|]. split; [exact FPA|]. split; [exact PIN| exact AL6].
  Qed.

   
   
   
   
  Local Lemma rw_cells_midA : forall m A pre mid post k, Z.of_nat (cells_size pre) = k ->
    rw_cells psegsAUS m A (pre ++ mid ++ post) -> rw_cells psegsAUS m (A + k) mid.
  Proof.
    intros m A pre mid post k Ek [[Hwf Hb] Hw].
    apply cells_wf_app in Hwf. destruct Hwf as [H1 H23].
    apply cells_wf_app in H23. destruct H23 as [H2 _].
    rewrite !cells_bytes_app in Hb.
    apply Mem.bytes_at_app in Hb. destruct Hb as [_ Hb].
    apply Mem.bytes_at_app in Hb. destruct Hb as [Hb _].
    rewrite (cells_bytes_length pre H1), Ek in Hb.
    rewrite !cells_size_app in Hw.
    split; [split; [exact H2| exact Hb]|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub; [exact Hw| lia| lia].
  Qed.

   
  Local Lemma rw_cells_nthA : forall m A cs k c, rw_cells psegsAUS m A cs -> nth_error cs k = Some c ->
    rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
  Proof.
    intros m A cs k c H Hn. destruct (nth_error_split cs k c Hn) as (l1 & l2 & -> & <-).
    replace (firstn (length l1) (l1 ++ c :: l2)) with l1
      by (rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all; reflexivity).
    exact (rw_cells_midA m A l1 [c] l2 _ eq_refl H).
  Qed.

   
  Local Lemma rw_cells_offA : forall m A cs k c off, rw_cells psegsAUS m A cs -> nth_error cs k = Some c ->
    Z.of_nat (cells_size (firstn k cs)) = off -> rw_cells psegsAUS m (A + off) [c].
  Proof. intros m A cs k c off H Hn <-. exact (rw_cells_nthA m A cs k c H Hn). Qed.

   
  Lemma sk_cellsA : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAUS m p [C4 (wz (gz_have g))]
    /\ rw_cells psegsAUS m (p + 8) [C8 (wz (if GzStateP.gz_next_live g then oa + gz_next g else nx))]
    /\ rw_cells psegsAUS m (p + 16) [C8 (wz (gz_pos g))]
    /\ rw_cells psegsAUS m (p + 72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]
    /\ rw_cells psegsAUS m (p + 88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]
    /\ rw_cells psegsAUS m (p + 92) [C4 (wz (gz_past g))]
    /\ rw_cells psegsAUS m (p + 112) [C8 (wz (gz_skip g))]
    /\ rw_cells psegsAUS m (p + 120) [C4 (wz (gz_err g))]
    /\ rw_cells psegsAUS m (p + 144) [C4 (wz (gz_avail_in g))].
  Proof.
    intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H.
    pose proof (rw_cells_offA m p _ 0 _ 0 H eq_refl eq_refl) as C0.
    pose proof (rw_cells_offA m p _ 2 _ 8 H eq_refl eq_refl) as C2.
    pose proof (rw_cells_offA m p _ 3 _ 16 H eq_refl eq_refl) as C3.
    pose proof (rw_cells_offA m p _ 13 _ 72 H eq_refl eq_refl) as C13.
    pose proof (rw_cells_offA m p _ 16 _ 88 H eq_refl eq_refl) as C16.
    pose proof (rw_cells_offA m p _ 17 _ 92 H eq_refl eq_refl) as C17.
    pose proof (rw_cells_offA m p _ 22 _ 112 H eq_refl eq_refl) as C22.
    pose proof (rw_cells_offA m p _ 23 _ 120 H eq_refl eq_refl) as C23.
    pose proof (rw_cells_offA m p _ 27 _ 144 H eq_refl eq_refl) as C27.
    unfold GzStateP.c4, GzStateP.c8 in *.
    rewrite Z.add_0_r in C0.
    exact (conj C0 (conj C2 (conj C3 (conj C13 (conj C16 (conj C17 (conj C22 (conj C23 C27)))))))).
  Qed.

   
   
   
  Lemma sk_core0A : forall (S : skip_siteA) (SP : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word)
      (fc0 : bv 32),
    entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ->
    skip_hinvA g0 d0 -> sk_st_preA (ss_fs S) p m0 RNG SP lo fr ->
    coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 d0 m0 LBL fc0 RNG g0.
  Proof using L3 L_ERRNOCELL L_SYSPRE W_AHEAP W_APRES W_ERRNO W_GLOB W_RAUXV W_RT W_SCHED W_STKSH W_SYS DF0.
    intros S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 ENT HI STP.
    pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
    destruct HI as (INV & (LOW & SUM) & F2S).
    destruct STP as (BLK & MID & _ & FPA).
    pose proof MID as (_ & (S0 & S1 & _) & MI & GEO & _).
    pose proof PRE0 as ((_ & _ & _ & _ & _ & P6 & _) & _).
    destruct (L_SYSPRE _ _ _ _ _ _ P6) as (_ & STK & LD).
    pose proof (Z.le_max_l GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU) as DMX.
    pose proof (sk_uspA (ss_fs S) SP lo DSK GEO S0 S1 ltac:(lia) LD) as USP.
    pose proof (@GzDpostSeqAU.gz_call_post_wrA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
                  rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                  aresv_okS W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L_SYSPRE L_ERRNOCELL W_SYS W_ERRNO
                  DSK TSK L RNG m0 m0 st0 d0 LB LBL FK raC (wz (SP - ss_fs S)) tp fc0 lo B
                  (bv_unsigned (wz (SP - ss_fs S))) (skX0A d0 LBL p g0) [] PRE0 ltac:(lia)
                  (Frame.munch_refl [] m0) (Frame.wmono_refl psegsAUS m0) (Forall_nil _) MI STK) as POST0.
    pose proof INV as (RH & _). pose proof RH as (_ & _ & _ & H4 & _).
    unfold GzBoundS.gz_sum in SUM.
    unfold sk_coreA.
    split; [exact POST0|].
    split; [intros x e Lx; left; exact Lx|].
    split; [intros x e k _ _ Lk; exact (LibBlkMapA.bmapA_In _ _ _ _ Lk)|].
    split; [intros x e _ E; exact E|]. split; [intros x e _ E; exact E|].
    split; [intros b0 _ _; reflexivity|]. split; [reflexivity|]. split; [intros b Hb; left; exact Hb|].
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    split; [exact REP0|]. split; [exact HEAP0|]. split; [exact INV|]. split; [exact LOW|].
    split; [reflexivity|]. split; [unfold GzBoundS.GZ_BND in *; lia|].
    split; [exact F2S|]. split; [exact MID|]. split; [exact BLK|]. split; [exact FPA| exact PIN0].
  Qed.

   
   
   
   
  Local Lemma sk_inv_eofresA : forall g, GzUngetcInvP.INV g -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    GzUngetcInvP.INV (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
  Proof.
    intros g (RH & RW & MO & CPY & EA & SZ0 & RNG) HE HA.
    assert (EF : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
    { apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact HE | apply Z.eqb_eq; exact HA]. }
    destruct (GzReadSkipW.INVW_eof g (conj (conj RH MO) RW) EF) as ((RH' & MO') & RW').
    split; [exact RH'|]. split; [exact RW'|]. split; [exact MO'|].
    split; [exact CPY|]. split; [exact EA|]. split; [exact SZ0|].
    exact (GzUngetcRepP.ranges_eofres g RNG).
  Qed.

  Local Lemma sk_low_eofresA : forall g, GzBoundS.gz_lowU g ->
    GzBoundS.gz_lowU (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
  Proof.
    intros g LOW. unfold GzBoundS.gz_lowU in *.
    change (gz_skip (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))) with 0.
    change (gz_pos (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))) with (gz_pos g).
    change (gz_have (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g))) with (gz_have g).
    lia.
  Qed.

   
  Local Lemma sk_rangesA : forall g, GzUngetcInvP.INV g ->
    gz_mode g = GZ_READ /\ 0 <= gz_have g /\ (0 < gz_have g -> gz_have g < 2 ^ 31) /\ 0 <= gz_skip g
    /\ (gz_eof g = 0 \/ gz_eof g = 1) /\ 0 <= gz_avail_in g < 2 ^ 31
    /\ - 2 ^ 31 <= gz_how g < 2 ^ 31 /\ - 2 ^ 31 <= gz_err g < 2 ^ 31.
  Proof.
    intros g (RH & _). destruct RH as (MD & H2 & _ & H4 & H5 & H6 & _ & H8 & _ & H10 & _ & _ & _ & _ & H15 & _ & _ & H18 & _).
    unfold LOOK, COPY, GZIP in H2. cbn [In] in H18.
    unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
      ZIface.Z_MEM_ERROR in H18.
    split; [exact MD|]. split; [exact H4|]. split; [intros HP; destruct (H5 HP); lia|]. split; [exact H8|].
    split; [exact H10|]. split; [lia|]. split; lia.
  Qed.

   
  Local Lemma sk_rd_trueA : forall g, gz_mode g = GZ_READ -> GzStateP.gz_rd g = true.
  Proof. intros g MD. unfold GzStateP.gz_rd. rewrite MD. apply Z.eqb_refl. Qed.

   
   
   
  Section Loop.
    Variables (S : skip_siteA) (SP lo B p : Z) (tp gp x1 x2 raC : word) (L : alayout) (RNG : footprint)
      (LB LBL : list ablk3) (FK : list ablock) (fr : list cell) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA)
      (fc0 : bv 32) (f : nat) (Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop).
    Hypothesis layout : GzipFetchLayoutAU.required L FK.
    Hypothesis ENT : entryA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0.
    Hypothesis HF : (GzReadM.GZ_RD_FUEL <= f)%nat.
    Hypothesis EXD : forall (R : sregsA) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32)
        (RNG' : footprint) (g' : gzst) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
        (F' : bvmap 5 word),
      R = ss_loop S p x1 x2 \/ R = ss_tail S p x1 x2 ->
      postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st' d' m' LBL' fc' RNG' g' -> gz_skip g' = 0 ->
      evtF psegsAUS RNG' (Q ((0, g'), d') st' RNG')
        (sk_msA (ss_fs S) R (ss_done S) ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc'
           m' SP).
    Hypothesis EXF : forall (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint)
        (g' : gzst) (ms' : machine_state),
      postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st' d' m' LBL' fc' RNG' g' -> gz_have g' = 0 ->
      (ss_fail S p x1 x2 gp tp m' SP ms' /\ ms_fcsr ms' = fc') ->
      evtF psegsAUS RNG' (Q ((-1, g'), d') st' RNG') ms'.

    #[local] Abbreviation core := (coreA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0).
    #[local] Abbreviation curA :=
      (@sk_curA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS
         gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 f).
    #[local] Abbreviation loopM n g := (fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr)
                                           (@GzReadFuel.rd_decomp strerr f) hk n f g).
    #[local] Abbreviation headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
      (sk_msA (ss_fs S) (ss_loop S p x1 x2) (ss_head S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m SP).
    #[local] Abbreviation eofres g := (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).

     
    Lemma sk_tickA : forall d : DSA, DState.d_alloc_n d <= DState.d_alloc_n d0 + 6 -> DState.d_alloc_n d < 2 ^ 31.
    Proof using ENT.
      clear HF. intros d H. pose proof ENT as (_ & _ & _ & _ & PRE0 & _).
      pose proof PRE0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & X9 & _)).
      assert (TW : 0 <= GzReadPW2.GZFETCH_TICKS_W) by (unfold GzReadPW2.GZFETCH_TICKS_W; lia). lia.
    Qed.

     
    Lemma bnd_coreA : forall st d m LBL1 fc RNG1 g,
      core st d m LBL1 fc RNG1 g -> forall k, In k (LB ++ LBL1) ->
        0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP.
    Proof using L3.
      clear HF. intros st d m LBL1 fc RNG1 g CORE k Ik.
      pose proof CORE as (POST & _).
      pose proof POST as ((_ & _ & _ & _ & AH & _) & _).
      assert (IN : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL1 FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Ik).
      destruct (L3 _ _ _ _ _ _ AH IN) as (A0 & S0 & AT).
      destruct k as [[pk A] n]. unfold GzCallAU.to_ablockS, LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in *. cbn in *. lia.
    Qed.

     
    Lemma post_of_coreA : forall st d m LBL1 fc RNG1 g,
      core st d m LBL1 fc RNG1 g -> DState.d_alloc_n d <= DState.d_alloc_n d0 + 6 ->
      postA (ss_fs S) SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st d m LBL1 fc RNG1 g.
    Proof using A_BLKEQ A_PTRND ENT.
      clear HF. intros st d m LBL1 fc RNG1 g (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW
                                    & PS & BND & F2S & MID & BLK & FPA & PIN) T.
      exact (sk_exitA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g ENT POST BK LK MK SELF
               NEW S32 CFG AL REP HEAP INV LOW ltac:(lia) F2S MID BLK FPA PIN T).
    Qed.

     
    Definition loop_atA (n : nat) : Prop :=
      forall (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32) (RNG1 : footprint) (g : gzst)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
        curA n st d m LBL1 fc RNG1 g ->
        ImplA.implMDA RNG1 (zlA (loopM n g) d) st Q (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).

     
    Lemma tail_exitA : forall st d m LBL1 fc RNG1 g (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
        (F : bvmap 5 word),
      core st d m LBL1 fc RNG1 g -> DState.d_alloc_n d <= DState.d_alloc_n d0 + 6 ->
      gz_eof g <> 0 -> gz_avail_in g = 0 ->
      evtF psegsAUS RNG1 (Q ((0, eofres g), d) st RNG1)
        (sk_msA (ss_fs S) (ss_tail S p x1 x2) (ss_rete S) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
           SP).
    Proof.
      intros st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CORE T HE HA.
      pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                          & F2S & MID & BLK & FPA & PIN).
      pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
      destruct PCS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P_eend).
      destruct (sk_rangesA g INV) as (MD & H4 & _ & H8 & _).
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & HC & _).
      destruct (sk_cellsA m p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC)
        as (_ & _ & _ & _ & _ & CPA & CK & _ & _).
      eapply ExecF.evtF_cut;
        [exact (P_eend x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (wz (gz_skip g)) F fc m p (gz_past g)
                  RNG1 SP lo fr FRS (conj BLK (conj MID (conj APART FPA))) CK CPA)|].
      intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & CK'
                  & CPA' & MU & STP').
      pose proof STP' as (_ & _ & _ & WM).
      pose proof (RET m m' _ p g _ REP HEAP (bnd_coreA _ _ _ _ _ _ _ CORE) CK' CPA' MU WM) as REP'.
      destruct (sk_storeA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g
                  [(p + 112, p + 120); (p + 92, p + 96)] m' ENT CORE (sk_tickA d T)
                  ltac:(repeat constructor; cbn [fst snd]; lia) MU STP') as (POST' & MID' & PIN').
      assert (BLK' : gz_blkA m' p).
      { destruct REP' as (pa' & ma' & ia' & oa' & nx' & st1' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & q1 & q2 & q3
                          & q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B'). exact B'. }
      apply (EXD (ss_tail S p x1 x2) st d m' LBL1 fc RNG1 (eofres g) ra t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4'
               t5' t6' F (or_intror eq_refl)); [| reflexivity].
      assert (PS' : gz_pos (eofres g) + gz_skip (eofres g) <= gz_pos g0 + gz_skip g0).
      { change (gz_pos (eofres g) + gz_skip (eofres g)) with (gz_pos g + 0). lia. }
      exact (sk_exitA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m' LBL1 fc RNG1 (eofres g) ENT POST' BK
               LK MK SELF NEW S32 CFG AL REP' HEAP (sk_inv_eofresA g INV HE HA) (sk_low_eofresA g LOW) PS' F2S MID' BLK'
               FPA PIN' T).
    Qed.

     
    Lemma turn_haveA : forall (n' : nat) (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32)
        (RNG1 : footprint) (g : gzst) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      curA (Datatypes.S n') st d m LBL1 fc RNG1 g -> gz_have g <> 0 -> loop_atA n' ->
      ImplA.implMDA RNG1 (zlA (loopM (Datatypes.S n') g) d) st Q
        (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
    Proof.
      intros n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (CORE & POT & SKP & (L0 & NX)) HV IH.
      pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                          & F2S & MID & BLK & FPA & PIN).
      pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
      destruct PCS as (P_part & P_lt & P_eq & _).
      destruct (sk_rangesA g INV) as (MD & H4 & H31 & H8 & _).
      pose proof INV as (_ & _ & _ & _ & _ & _ & RG).
      pose proof (GzUngetcRepP.ranges_facts g RG) as (RH0 & RP & RS & (RS0 & RPH) & RPB).
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & HC & _ & _ & _ & _ & _ & rest & _).
      destruct (sk_cellsA m p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC)
        as (CV & CX & CP & _ & _ & _ & CK & _ & _).
      set (nxv := if GzStateP.gz_next_live g then oa + gz_next g else nx) in CX.
      assert (HP : 0 < gz_have g) by lia.
      pose proof (H31 HP) as H31'.
      assert (physical:buffered_bounds nxv (gz_pos g) (gz_have g)).
      { pose proof INV as (read & _).
        assert (band:forall k, In k (LB++LBL1) -> 0<LibBlkMapA.ab3_addr k /\ LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP).
        { intros k member. pose proof POST as ((_ & _ & _ & _ & heap & _) & _).
          pose proof (A_ABOVE L RNG1 _ _ m (GzCallAU.to_ablockS k) heap ltac:(apply in_or_app;left;apply in_map;exact member)) as hi.
          change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr k) in hi.
          pose proof (bnd_coreA _ _ _ _ _ _ _ CORE k member) as (_ & _ & max).
          assert (positive:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity). clear -hi max positive;lia. }
        pose proof (GzipSkipCursorAU.range gz_defrep gz_infrep _ _ _ _ _ _ _ _ nx _ rest HEAP band read HP) as cursor.
        cbv zeta in cursor;fold nxv in cursor. destruct cursor as [start stop]. unfold buffered_bounds.
        split;[exact start|]. split;[exact stop|].
        unfold GzStateS.GZ_OFF_MAX in RPB. clear -RPH RPB SKP H31';lia. }
      pose proof (GzReadSkipW.psiL_ge0 g) as PSI.
      assert (STPRE : sk_st_preA (ss_fs S) p m RNG1 SP lo fr) by exact (conj BLK (conj MID (conj APART FPA))).
      assert (KS : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
      assert (E1 : negb (gz_have g =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; exact HV).
      cbn [GzReadM.gz_skip_loop]. rewrite E1. cbv iota.
       
      assert (NEWC : forall m', sk_st_postA (ss_fs S) m m' SP lo fr ->
                Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m' ->
                repA m' (bmapA (DState.d_blocks d) LBL1) p (GzReadM.gz_skip_have_m g) ->
                core st d m' LBL1 fc RNG1 (GzReadM.gz_skip_have_m g)).
      { intros m' STP' MU REP'.
        destruct (sk_storeA S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g
                    [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m' ENT CORE
                    (sk_tickA d ltac:(lia)) ltac:(repeat constructor; cbn [fst snd]; lia) MU STP') as (POST' & MID' & PIN').
        assert (BLK' : gz_blkA m' p).
        { destruct REP' as (pa' & ma' & ia' & oa' & nx' & st1' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & q1 & q2
                            & q3 & q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B'). exact B'. }
        unfold sk_coreA.
        split; [exact POST'|]. split; [exact BK|]. split; [exact LK|]. split; [exact OK|]. split; [exact OW|].
        split; [exact MK|]. split; [exact SELF|]. split; [exact NEW|]. split; [exact S32|]. split; [exact CFG|].
        split; [exact AL|]. split; [exact REP'|]. split; [exact HEAP|].
        split; [exact (GzUngetcSkipP.inv_skip_have g INV HP)|].
        split; [exact (GzUngetcSkipP.lowU_skip_have g RG LOW)|].
        split; [rewrite (GzUngetcSkipP.ps_skip_have g RG); exact PS|].
        split; [rewrite (GzUngetcSkipP.ps_skip_have g RG); exact BND|].
        split; [exact F2S|]. split; [exact MID'|]. split; [exact BLK'|]. split; [exact FPA| exact PIN']. }
      destruct (Z.lt_trichotomy (gz_have g) (gz_skip g)) as [LT | [EQ | GT]].
      -  
        assert (MN : Z.min (gz_have g) (gz_skip g) = gz_have g) by lia.
        assert (E2 : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = false) by (apply Z.eqb_neq; rewrite KS; lia).
        rewrite E2. cbv iota.
        rewrite ZliftSKitA.implMDA_is_implMF.
        eapply ZliftSKitF.implMF_evt;
          [exact (P_part x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_have g) (gz_skip g) nxv
                    (gz_pos g) RNG1 SP lo fr FRS STPRE CV CK CX CP physical ltac:(lia) ltac:(lia))|].
        intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & CV'
                    & CX' & CP' & CK' & MU & STP').
        rewrite <- ZliftSKitA.implMDA_is_implMF.
        pose proof STP' as (_ & _ & _ & WM).
        assert (REP' : repA m' (bmapA (DState.d_blocks d) LBL1) p (GzReadM.gz_skip_have_m g)).
        { apply (RSH m m' _ p g nxv _ REP HEAP (bnd_coreA _ _ _ _ _ _ _ CORE) MD HP ltac:(lia) CX); try rewrite MN;
            [rewrite Z.sub_diag; exact CV' | exact CX' | exact CP' | exact CK' | exact MU | exact WM]. }
        apply (IH st d m' LBL1 fc RNG1 (GzReadM.gz_skip_have_m g) ra t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4'
                 t5' t6' F).
        split; [exact (NEWC m' STP' MU REP')|].
        split; [rewrite (GzReadSkipW.psiL_skip_have g); exact POT|].
        split; [rewrite KS; lia|].
        exists L0. inversion NX as [n0 g1 gh1 N0 C2 C3]. apply (C2 HV). rewrite KS. lia.
      -  
        assert (MN : Z.min (gz_have g) (gz_skip g) = gz_skip g) by lia.
        assert (E2 : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = true) by (apply Z.eqb_eq; rewrite KS; lia).
        rewrite E2. cbv iota.
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
                 (0, GzReadM.gz_skip_have_m g) d st Q _ eq_refl).
        rewrite EQ in CV.
        eapply ExecF.evtF_cut;
          [exact (P_eq x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_skip g) nxv (gz_pos g) RNG1
                    SP lo fr FRS STPRE CV CK CX CP ltac:(now rewrite <-EQ) ltac:(lia))|].
        intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & CV'
                    & CX' & CP' & CK' & MU & STP').
        pose proof STP' as (_ & _ & _ & WM).
        assert (REP' : repA m' (bmapA (DState.d_blocks d) LBL1) p (GzReadM.gz_skip_have_m g)).
        { apply (RSH m m' _ p g nxv _ REP HEAP (bnd_coreA _ _ _ _ _ _ _ CORE) MD HP ltac:(lia) CX); try rewrite MN;
            [replace (gz_have g - gz_skip g) with 0 by lia; exact CV' | exact CX' | exact CP'
            | rewrite Z.sub_diag; exact CK' | exact MU | exact WM]. }
        apply (EXD (ss_loop S p x1 x2) st d m' LBL1 fc RNG1 (GzReadM.gz_skip_have_m g) ra t0' t1' t2' a0' a1' a2' a3' a4'
                 a5' a6' a7' t3' t4' t5' t6' F (or_introl eq_refl)); [| rewrite KS; lia].
        apply (post_of_coreA _ _ _ _ _ _ _ (NEWC m' STP' MU REP')). lia.
      -  
        assert (MN : Z.min (gz_have g) (gz_skip g) = gz_skip g) by lia.
        assert (E2 : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = true) by (apply Z.eqb_eq; rewrite KS; lia).
        rewrite E2. cbv iota.
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _
                 (0, GzReadM.gz_skip_have_m g) d st Q _ eq_refl).
        eapply ExecF.evtF_cut;
          [exact (P_lt x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_have g) (gz_skip g) nxv
                    (gz_pos g) RNG1 SP lo fr FRS STPRE CV CK CX CP physical ltac:(lia) ltac:(lia))|].
        intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & CV'
                    & CX' & CP' & CK' & MU & STP').
        pose proof STP' as (_ & _ & _ & WM).
        assert (REP' : repA m' (bmapA (DState.d_blocks d) LBL1) p (GzReadM.gz_skip_have_m g)).
        { apply (RSH m m' _ p g nxv _ REP HEAP (bnd_coreA _ _ _ _ _ _ _ CORE) MD HP ltac:(lia) CX); try rewrite MN;
            [exact CV' | exact CX' | exact CP' | rewrite Z.sub_diag; exact CK' | exact MU | exact WM]. }
        apply (EXD (ss_loop S p x1 x2) st d m' LBL1 fc RNG1 (GzReadM.gz_skip_have_m g) ra t0' t1' t2' a0' a1' a2' a3' a4'
                 a5' a6' a7' t3' t4' t5' t6' F (or_introl eq_refl)); [| rewrite KS; lia].
        apply (post_of_coreA _ _ _ _ _ _ _ (NEWC m' STP' MU REP')). lia.
    Qed.

    

    Lemma turn_fetchA : forall (n' : nat) (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32)
        (RNG1 : footprint) (g : gzst) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      curA (Datatypes.S n') st d m LBL1 fc RNG1 g -> gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
      loop_atA n' ->
      ImplA.implMDA RNG1 (zlA (loopM (Datatypes.S n') g) d) st Q
        (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
    Proof.
      intros n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV NE IH.
      pose proof CUR as (CORE & _).
      pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                          & F2S & MID & BLK & FPA & PIN).
      pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
      destruct PCS as (_ & _ & _ & P_fn & P_fp & _ & P_rok & P_rhv & P_rno & _).
      destruct (sk_rangesA g INV) as (MD & H4 & H31 & H8 & HE01 & HAV & _).
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & HC & _).
      destruct (sk_cellsA m p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC)
        as (CV & _ & _ & _ & CE & _ & _ & _ & CA).
      rewrite (sk_rd_trueA g MD) in CE. cbn [GzStateP.pick] in CE. rewrite HV in CV.
      assert (STPRE : sk_st_preA (ss_fs S) p m RNG1 SP lo fr) by exact (conj BLK (conj MID (conj APART FPA))).
      assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
      assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false).
      { destruct (gz_eof g =? 0) eqn:X; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:Y; [|reflexivity].
        exfalso. apply NE. split; [apply Z.eqb_neq; exact X | apply Z.eqb_eq; exact Y]. }
      cbn [GzReadM.gz_skip_loop]. rewrite E1, E2. cbv iota.
       
      assert (PFX : evtF psegsAUS RNG1
                      (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
                         ms' = sk_msA (ss_fs S) (ss_loop S p x1 x2) AddrAUS.f_gz_fetch (wz (ss_retf S)) gp tp t0' t1' t2'
                                 (wz p) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F fc m SP)
                      (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)).
      { destruct (Z.eq_dec (gz_eof g) 0) as [HE|HE].
        - rewrite HE in CE. exact (P_fn x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG1 SP lo fr
                                      FRS STPRE CV CE).
        - assert (HA : gz_avail_in g <> 0) by (intros HA; apply NE; split; assumption).
          exact (P_fp x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_eof g) (gz_avail_in g) RNG1
                   SP lo fr FRS STPRE CV CE CA ltac:(lia) HE ltac:(lia)). }
      rewrite ZliftSKitA.implMDA_is_implMF.
      eapply ZliftSKitF.implMF_evt; [exact PFX|].
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      rewrite <- ZliftSKitA.implMDA_is_implMF.
      apply (FETCHT S f n' SP lo B p tp gp x1 x2 raC L RNG LB LBL FK fr layout m0 d0 g0 st0 fc0 st d m LBL1 fc RNG1 g t0' t1' t2'
               a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F Q HF ENT CUR HV NE).
       
      intros rcF g1 st2 d2 m2 LBL2 fc2 RNG2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F' (CORE2 & RC & SKP1 & T2 & NEX).
      pose proof CORE2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & REP2 & _ & INV2 & _ & _ & _ & _ & MID2 & BLK2 & FPA2
                           & _).
      pose proof MID2 as (_ & _ & _ & _ & NFP2).
      destruct (sk_rangesA g1 INV2) as (MD2 & H42 & H312 & H82 & _).
      pose proof INV2 as (_ & _ & _ & _ & _ & _ & RG2).
      pose proof (GzUngetcRepP.ranges_facts g1 RG2) as (_ & _ & RS2 & _).
      pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2' & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3
                          & q4 & _ & HC2 & _).
      destruct (sk_cellsA m2 p g1 pa2 ma2 ia2 oa2 nx2 st2' jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 HC2)
        as (CV2 & _ & _ & _ & _ & _ & CK2 & _ & _).
      unfold GzUngetcSkipS.skip_after. cbv beta iota.
      destruct (Z.eq_dec rcF (-1)) as [R1|R1]; [destruct (Z.eq_dec (gz_have g1) 0) as [H0|H0]|].
      -  
        assert (EB : (rcF =? -1) && (gz_have g1 =? 0) = true) by (rewrite R1, H0; reflexivity).
        rewrite EB. cbv iota.
        apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG2 _ ZHooksD.G0 _ (-1, g1) d2 st2 Q _
                 eq_refl).
        subst rcF. rewrite H0 in CV2.
        eapply ExecF.evtF_cut;
          [exact (P_rno x1 x2 (wz (ss_retf S)) gp tp u0 u1 u2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F' fc2 m2 p RNG2
                    SP BLK2 NFP2 FPA2 CV2)|].
        intros ms' FAIL. exact (EXF st2 d2 m2 LBL2 fc2 RNG2 g1 ms' (post_of_coreA _ _ _ _ _ _ _ CORE2 T2) H0 FAIL).
      -  
        assert (EB : (rcF =? -1) && (gz_have g1 =? 0) = false)
          by (rewrite R1, (proj2 (Z.eqb_neq (gz_have g1) 0) H0); reflexivity).
        assert (ES : (gz_skip g1 =? 0) = false) by (apply Z.eqb_neq; lia).
        rewrite EB, ES. cbv iota.
        subst rcF.
        rewrite ZliftSKitA.implMDA_is_implMF.
        eapply ZliftSKitF.implMF_evt;
          [exact (P_rhv x1 x2 (wz (ss_retf S)) gp tp u0 u1 u2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F' fc2 m2 p
                    (gz_have g1) (gz_skip g1) RNG2 SP BLK2 NFP2 FPA2 CV2 CK2
                    ltac:(pose proof (H312 ltac:(lia)); lia) ltac:(lia))|].
        intros ms' (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->).
        rewrite <- ZliftSKitA.implMDA_is_implMF.
        destruct (NEX ltac:(intros [_ X]; exact (H0 X))) as (POT2 & NXS).
        apply (IH st2 d2 m2 LBL2 fc2 RNG2 g1 (wz (ss_retf S)) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F').
        split; [exact CORE2|]. split; [exact POT2|]. split; [exact SKP1|]. exact (NXS ltac:(lia)).
      -  
        assert (R0 : rcF = 0) by (destruct RC as [R|R]; [exact R | contradiction]).
        subst rcF.
        assert (EB : (0 =? -1) && (gz_have g1 =? 0) = false) by reflexivity.
        assert (ES : (gz_skip g1 =? 0) = false) by (apply Z.eqb_neq; lia).
        rewrite EB, ES. cbv iota.
        rewrite ZliftSKitA.implMDA_is_implMF.
        eapply ZliftSKitF.implMF_evt;
          [exact (P_rok x1 x2 (wz (ss_retf S)) gp tp u0 u1 u2 (wz 0) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F' fc2 m2 p
                    (gz_skip g1) RNG2 SP BLK2 NFP2 FPA2 CK2 ltac:(lia))|].
        intros ms' (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->).
        rewrite <- ZliftSKitA.implMDA_is_implMF.
        destruct (NEX ltac:(intros [X _]; lia)) as (POT2 & NXS).
        apply (IH st2 d2 m2 LBL2 fc2 RNG2 g1 (wz (ss_retf S)) v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F').
        split; [exact CORE2|]. split; [exact POT2|]. split; [exact SKP1|]. exact (NXS ltac:(lia)).
    Qed.

     
    Lemma turn_eof_plainA : forall (n' : nat) (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32)
        (RNG1 : footprint) (g : gzst) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      curA (Datatypes.S n') st d m LBL1 fc RNG1 g -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
      ~ (gz_how g = GZIP /\ gz_err g = ZIface.Z_OK) ->
      ImplA.implMDA RNG1 (zlA (loopM (Datatypes.S n') g) d) st Q
        (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
    Proof.
      intros n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (CORE & POT & _) HV HE HA HNM.
      pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                          & F2S & MID & BLK & FPA & PIN).
      pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
      destruct PCS as (_ & _ & _ & _ & _ & P_end & _ & _ & _ & _ & P_ehow & P_eperr & _).
      destruct (sk_rangesA g INV) as (MD & H4 & _ & H8 & HE01 & HAV & HHOW & HERR).
      pose proof (GzReadSkipW.psiL_ge0 g) as PSI.
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & HC & _).
      destruct (sk_cellsA m p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC)
        as (CV & _ & _ & CH & CE & _ & _ & CR & CA).
      rewrite (sk_rd_trueA g MD) in CH, CE. cbn [GzStateP.pick] in CH, CE. rewrite HV in CV. rewrite HA in CA.
      assert (STPRE : sk_st_preA (ss_fs S) p m RNG1 SP lo fr) by exact (conj BLK (conj MID (conj APART FPA))).
      assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
      assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
      { rewrite HA. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]. }
      assert (E3 : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = false).
      { destruct (gz_how g =? GZIP) eqn:X; destruct (gz_err g =? ZIface.Z_OK) eqn:Y; try reflexivity.
        exfalso. apply HNM. split; [apply Z.eqb_eq; exact X | apply Z.eqb_eq; exact Y]. }
      cbn [GzReadM.gz_skip_loop]. rewrite E1, E2, E3. cbv iota.
      apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ (0, eofres g) d st Q _
               eq_refl).
      eapply ExecF.evtF_cut;
        [exact (P_end x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_eof g) RNG1 SP lo fr FRS
                  STPRE CV CE CA ltac:(lia) HE)|].
      intros ms' (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->).
      assert (PL : evtF psegsAUS RNG1
                     (fun ms' => exists (w0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word),
                        ms' = sk_msA (ss_fs S) (ss_tail S p x1 x2) (ss_rete S) ra gp tp w0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7
                                w3 w4 w5 w6 F fc m SP)
                     (sk_msA (ss_fs S) (ss_loop S p x1 x2) (ss_eof S) ra gp tp v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5
                        v6 F fc m SP)).
      { destruct (Z.eq_dec (gz_how g) GZIP) as [HW|HW].
        - assert (HR : gz_err g <> ZIface.Z_OK) by (intros HR; apply HNM; split; assumption).
          rewrite HW in CH. unfold GZIP in CH. unfold ZIface.Z_OK in HR.
          exact (P_eperr x1 x2 ra gp tp v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F fc m p (gz_err g) RNG1 SP lo fr
                   FRS STPRE CH CR ltac:(lia) HR).
        - unfold GZIP in HW.
          exact (P_ehow x1 x2 ra gp tp v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F fc m p (gz_how g) RNG1 SP lo fr
                   FRS STPRE CH ltac:(lia) HW). }
      eapply ExecF.evtF_cut; [exact PL|].
      intros ms'' (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & ->).
      exact (tail_exitA st d m LBL1 fc RNG1 g ra w0 w1 w2 e0 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 F CORE ltac:(lia) HE HA).
    Qed.

     
    Lemma turn_eof_msgA : forall (n' : nat) (st : PStateA) (d : DSA) (m : mem) (LBL1 : list ablk3) (fc : bv 32)
        (RNG1 : footprint) (g : gzst) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      curA (Datatypes.S n') st d m LBL1 fc RNG1 g -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
      gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
      ImplA.implMDA RNG1 (zlA (loopM (Datatypes.S n') g) d) st Q
        (headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
    Proof.
      intros n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV HE HA HW HR.
      pose proof CUR as (CORE & _).
      pose proof CORE as (POST & BK & LK & OK & OW & MK & SELF & NEW & S32 & CFG & AL & REP & HEAP & INV & LOW & PS & BND
                          & F2S & MID & BLK & FPA & PIN).
      pose proof ENT as (PCS & EVF & EVE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & _).
      destruct PCS as (_ & _ & _ & _ & _ & P_end & _ & _ & _ & P_eerr & _).
      destruct (sk_rangesA g INV) as (MD & H4 & _ & H8 & HE01 & HAV & HHOW & HERR).
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & HC & _).
      destruct (sk_cellsA m p g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HC)
        as (CV & _ & _ & CH & CE & _ & _ & CR & CA).
      rewrite (sk_rd_trueA g MD) in CH, CE. cbn [GzStateP.pick] in CH, CE. rewrite HV in CV. rewrite HA in CA.
      rewrite HW in CH. unfold GZIP in CH. rewrite HR in CR. unfold ZIface.Z_OK in CR.
      assert (STPRE : sk_st_preA (ss_fs S) p m RNG1 SP lo fr) by exact (conj BLK (conj MID (conj APART FPA))).
      assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
      assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
      { rewrite HA. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]. }
      assert (E3 : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = true) by (rewrite HW, HR, !Z.eqb_refl; reflexivity).
      cbn [GzReadM.gz_skip_loop]. rewrite E1, E2, E3. cbv iota.
      rewrite ZliftSKitA.implMDA_is_implMF.
      eapply ZliftSKitF.implMF_evt;
        [exact (P_end x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p (gz_eof g) RNG1 SP lo fr FRS
                  STPRE CV CE CA ltac:(lia) HE)|].
      intros ms' (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & ->).
      eapply ZliftSKitF.implMF_evt;
        [exact (P_eerr x1 x2 ra gp tp v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F fc m p RNG1 SP lo fr FRS STPRE CH CR)|].
      intros ms'' (w0 & w1 & w2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & ->).
      rewrite <- ZliftSKitA.implMDA_is_implMF.
      apply (EOFT S f n' SP lo B p tp gp x1 x2 raC L RNG LB LBL FK fr m0 d0 g0 st0 fc0 st d m LBL1 fc RNG1 g w0 w1 w2 e3 e4
               e5 e6 e7 w3 w4 w5 w6 F Q HF ENT CUR HV HE HA HW HR).
      intros st' d' m' LBL' fc' RNG' g'' y0 y1 y2 z0 z1 z2 z3 z4 z5 z6 z7 y3 y4 y5 y6 F' CORE' T' HV' HE' HA'.
      unfold GzUngetcSkipS2.eof_after.
      apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG' _ ZHooksD.G0 _ (0, eofres g'') d' st' Q _
               eq_refl).
      exact (tail_exitA st' d' m' LBL' fc' RNG' g'' (wz (ss_rete S)) y0 y1 y2 z0 z1 z2 z3 z4 z5 z6 z7 y3 y4 y5 y6 F' CORE'
               T' HE' HA').
    Qed.

     
    Lemma loop_allA : forall n, loop_atA n.
    Proof.
      induction n as [|n' IH]; intros st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR.
      - exfalso. destruct CUR as (_ & _ & _ & (L0 & NX)). inversion NX; try congruence.
      - destruct (Z.eq_dec (gz_have g) 0) as [HV|HV];
          [| exact (turn_haveA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV IH)].
        destruct (Z.eq_dec (gz_eof g) 0) as [HE|HE].
        { exact (turn_fetchA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV
                   (fun H => proj1 H HE) IH). }
        destruct (Z.eq_dec (gz_avail_in g) 0) as [HA|HA].
        2:{ exact (turn_fetchA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV
                     (fun H => HA (proj2 H)) IH). }
        destruct (Z.eq_dec (gz_how g) GZIP) as [HW|HW]; [destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [HR|HR]|].
        + exact (turn_eof_msgA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV HE HA HW HR).
        + exact (turn_eof_plainA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV HE HA
                   (fun H => HR (proj2 H))).
        + exact (turn_eof_plainA n' st d m LBL1 fc RNG1 g ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV HE HA
                   (fun H => HW (proj1 H))).
    Qed.
  End Loop.

   
   
   
  Theorem skip_loop_okA : forall S : skip_siteA,
    ltac:(with_layout (@skip_loop_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S)).
  Proof.
    intros S n f p SP lo B g d st L RNG LB LBL FK m layout x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 raC F fc fr Q
      PCS EVF EVE HF NX SK0 FRS FSZ PRE0 REP0 HEAP0 HI0 STP PIN0 LIT EXD EXF.
    pose proof STP as (_ & _ & APART & _).
    assert (ENT : entryA S SP tp L RNG LB LBL FK lo B p fr m d g st raC fc)
      by exact (conj PCS (conj EVF (conj EVE (conj FRS (conj PRE0 (conj PIN0 (conj APART (conj REP0 (conj HEAP0
                  (conj LIT FSZ)))))))))).
    pose proof (sk_core0A S SP tp L RNG LB LBL FK lo B p fr m d g st raC fc ENT HI0 STP) as CORE0.
    apply (loop_allA S SP lo B p tp gp x1 x2 raC L RNG LB LBL FK fr m d g st fc f Q layout ENT HF EXD EXF n st d m LBL fc RNG g ra
             t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F).
    split; [exact CORE0|]. split; [pose proof (GzReadSkipW.psiL_range g); lia|]. split; [exact SK0|].
    exists []. exact NX.
  Qed.
End SkipLoopPf.
