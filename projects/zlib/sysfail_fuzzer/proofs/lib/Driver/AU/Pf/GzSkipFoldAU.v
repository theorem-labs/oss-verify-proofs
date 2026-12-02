(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzStateAU GzStateKeepAU GzDpostSeqAU
  GzKeepTransAU GzFpKeepSAU GzRclientLawsAU GzPostFoldAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU GzSkipInvAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition sk_frame_okA (S : skip_siteA) : Prop :=
  forall (p : Z) (fr : list cell), ss_fr S p fr -> Z.of_nat (cells_size fr) <= ss_fs S.

 
Lemma sk_tobA : forall k : ablk3,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr (GzCallAU.to_ablockS k) = LibBlkMapA.ab3_addr k
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size (GzCallAU.to_ablockS k) = LibBlkMapA.ab3_size k.
Proof. intros [[q a] n]. split; reflexivity. Qed.

 
Lemma sk_lookup_inA : forall (x : N) (bl : list (N * (aptrA * Z))) (e : aptrA * Z),
  ZHooksD.blk_lookup x bl = Some e -> In (x, e) bl.
Proof.
  intros x bl e. induction bl as [|[b' pq] bl IH]; cbn [ZHooksD.blk_lookup]; [discriminate|].
  destruct (N.eqb_spec b' x) as [<-|_]; [intros H; injection H as ->; left; reflexivity| intros H; right; exact (IH H)].
Qed.

 
Lemma sk_ids_ltA : forall (bl : list (N * (aptrA * Z))) (n : Z) (x : N) (e : aptrA * Z),
  GzCallAU.gz_ids_okA bl n -> ZHooksD.blk_lookup x bl = Some e -> Z.of_N x < n.
Proof.
  intros bl n x e [F _] H. pose proof (sk_lookup_inA x bl e H) as I. rewrite Forall_forall in F. exact (F _ I).
Qed.

 
Lemma sk_img_okA : AddrAUS.img_lo <= AddrAUS.img_hi /\ AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI.
Proof. split; vm_compute; discriminate. Qed.

Section SkipFoldA.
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
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU : Z.
  Variable LOCPS : Z.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

   
  Hypothesis L_SYSPRE : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis A_FRESH : GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis A_FKAP : GzPostFoldAU.GZA_AHEAP_FK_APART AHEAPS.
  Hypothesis A_BLKEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis A_PTRND : GzFpKeepSAU.GZA_AHEAP_PTR_NODUP AHEAPS.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis A_FP : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis A_OFFLOC : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.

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

   
  Lemma sk_fp_listedA : forall (m : mem) (Lm : N -> option ablk3) (p : Z) (g : gzst) (LBx : list ablk3) (a : Z),
    repA m Lm p g -> GzStateBlkA.gz_in_heapA Lm g LBx -> GzStateBlkA.gzfpA Lm p g a ->
    exists k, In k LBx /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
  Proof using Type.
    intros m Lm p g LBx a HR (_ & HB & _) Ha.
    unfold GzReadSAU.repA, GzStateAU.gzrepA in HR.
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hs & _).
    destruct Ha as [Hst | (b & k & Hb & _ & Lk & Hk)].
    - destruct Hs as (k0 & Lk0 & Ak0 & Sk0).
      assert (SELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
      destruct (HB (gz_self g) SELF) as (k1 & Lk1 & Ik1). rewrite Lk0 in Lk1. injection Lk1 as <-.
      exists k0. split; [exact Ik1| lia].
    - destruct (HB b Hb) as (k1 & Lk1 & Ik1). rewrite Lk in Lk1. injection Lk1 as <-.
      exists k. split; [exact Ik1| exact Hk].
  Qed.

   
  Lemma sk_pre_nextA : forall (SP : Z) (FS : Z) (tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (lo B p : Z) (m0 : mem) (d0 : DSA) (g0 : gzst) (st0 : PStateA) (raC : word) (fc0 : bv 32) (T0 : Z)
      (D2 T2 : Z) (ra2 : word) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint),
    call_preA DSK T0 L RNG m0 st0 d0 LB LBL FK raC (wz (SP - FS)) tp fc0 lo B ->
    lpinA m0 tp ->
    repA m0 (bmapA (DState.d_blocks d0) LBL) p g0 ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d0) LBL) g0 (LB ++ LBL) ->
    call_postA DSK (wz (SP - FS)) tp L RNG LB LBL FK (skX0A d0 LBL p g0) lo m0 st' d' m' LBL' fc' B RNG' ->
    0 < D2 <= DSK -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2 ^ 31 ->
    call_preA D2 T2 L RNG' m' st' d' LB LBL' FK ra2 (wz (SP - FS)) tp fc' lo B /\ lpinA m' tp.
  Proof using L_SYSPRE N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO A_OFFLOC.
    intros SP FS tp L RNG LB LBL FK lo B p m0 d0 g0 st0 raC fc0 T0 D2 T2 ra2 st' d' m' LBL' fc' RNG'
      PRE0 PIN0 REP0 HEAP0 POST HD HRA S32 CFG ALC HT.
    pose proof PRE0 as PRE0x. destruct PRE0x as [(Q1 & _) (Z1 & _)].
    assert (HX : forall a, GzCallAU.gz_locale_fpA LOCPS tp a -> ~ skX0A d0 LBL p g0 a).
    { intros a HL [HF | []].
      destruct (sk_fp_listedA m0 _ p g0 (LB ++ LBL) a REP0 HEAP0 HF) as (k & Ik & Hk).
      destruct (sk_tobA k) as [E1 E2].
      apply (A_OFFLOC L RNG (ModelA.psa_m st0) (GzCallAU.gz_blocksA LB LBL FK) m0 (GzCallAU.to_ablockS k) a Q1
               (GzFpKeepSAU.in_gz_blocksA LB LBL FK k Ik)); [rewrite E1, E2; exact Hk|].
      rewrite <- Z1. exact HL. }
    destruct sk_img_okA as [I0 I1].
    exact (@GzDpostSeqAU.gz_call_pre_nextA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
             aresv_okS LOCPS L_SYSPRE N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
             DSK T0 D2 T2 L RNG RNG' m0 st0 d0 LB LBL FK raC ra2 (wz (SP - FS)) tp fc0 lo B (skX0A d0 LBL p g0) st' d' m'
             LBL' fc' PRE0 PIN0 POST HX HD HRA S32 CFG ALC HT).
  Qed.

   
  Lemma sk_preA : forall S : skip_siteA,
    @sk_pre_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S.
  Proof using L_SYSPRE N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO A_OFFLOC.
    intros S. unfold sk_pre_stmtA.
    intros SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st1 d1 m1 LBL1 fc1 RNG1 g1 D2 T2 ra2 ENT CORE HD HRA HT.
    destruct ENT as (_ & _ & _ & _ & PRE0 & PIN0 & _ & REP0 & HEAP0 & _).
    destruct CORE as (POST & _ & _ & _ & _ & _ & _ & _ & S32 & CFG & ALC & _).
    exact (proj1 (sk_pre_nextA SP (ss_fs S) tp L RNG LB LBL FK lo B p m0 d0 g0 st0 raC fc0 _ D2 T2 ra2 st1 d1 m1
                    LBL1 fc1 RNG1 PRE0 PIN0 REP0 HEAP0 POST HD HRA S32 CFG ALC HT)).
  Qed.

   
  Lemma sk_foldA : forall S : skip_siteA,
    @sk_fold_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S.
  Proof using L_SYSPRE N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO L3 A_TRANS A_MONO A_LIST C_APRES C_ABOVE C_STKSH X_STKSH
      X_BELOW C_HEAP A_NONCL A_FRESH A_FKAP A_BLKEQ A_PTRND A_IDEQ A_FP A_OFFLOC A_OFFSH.
    intros S. unfold sk_fold_stmtA.
    intros SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st1 d1 m1 LBL1 fc1 RNG1 g1 Dk Xk st2 d2 m2 LBL2 fc2
      RNG2 g2 ENT CORE HD0 HDK HD8 XKF POSTk BKk LKk OLDk OWNk MKk SELFk NEWk S32k CFGk ALCk AL2 REP2 HEAP2 INV2 LOW2
      PS2 BND2 F2S2.
    pose proof ENT as (PCS & RFE & REE & FRS & PRE0 & PIN0 & APART & REP0 & HEAP0 & LIT & FSZ).
    pose proof CORE as (POST1 & BK1 & LK1 & OLD1 & OWN1 & MK1 & SELF1 & NEW1 & S321 & CFG1 & ALC1 & REP1 & HEAP1
                        & INV1 & LOW1 & PS1 & BND1 & F2S1 & MID1 & BLK1 & FP1 & PIN1).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
     
    pose proof PRE0 as PRE0x. destruct PRE0x as [(Q1 & Q2 & Q3 & _) (Z1 & _ & Z3 & _ & _ & _ & _ & _ & _ & _ & Z11 & _)].
    assert (AL1 : DState.d_alloc_n d1 < 2 ^ 31) by lia.
    destruct (sk_pre_nextA SP (ss_fs S) tp L RNG LB LBL FK lo B p m0 d0 g0 st0 raC fc0 _ DSK 0 raC st1 d1 m1 LBL1 fc1
                RNG1 PRE0 PIN0 REP0 HEAP0 POST1 ltac:(lia) Z3 S321 CFG1 ALC1 ltac:(lia)) as [PRE1 _].
    destruct PRE1 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (Y1 & Y2 & Y3 & Y4 & Y5 & _)].
    destruct (L_SYSPRE _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    set (sp := wz (SP - ss_fs S)) in *.
    set (X0 := skX0A d0 LBL p g0) in *.
    set (Xf := GzStateBlkA.gzfpA (bmapA (DState.d_blocks d1) LBL1) p g1) in *.
     
    pose proof MID1 as MID1x. destruct MID1x as (FR1 & ST1 & MI1 & GEO1 & FI1 & FI2).
    pose proof GEO1 as (GE1 & GE2 & GE3 & GE4 & GE5).
    pose proof (ExecF.rng_bounds RNG1 (SP - ss_fs S) (ss_fs S) FI2) as (RB0 & RB1).
    assert (SPV : bv_unsigned sp = SP - ss_fs S).
    { unfold sp. change (Z_to_bv 64 (SP - ss_fs S)) with (Mem.wa (SP - ss_fs S)). apply Mem.wa_unsigned. lia. }
    assert (ATSP : ATOP <= bv_unsigned sp) by lia.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
     
    assert (XKL : forall a, Xk a -> exists k, In k (LB ++ LBL1)
                    /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
      by (intros a Ha; exact (sk_fp_listedA m1 _ p g1 _ a REP1 HEAP1 (XKF a Ha))).
    assert (XKB : forall a, Xk a -> a < ATOP).
    { intros a Ha. destruct (XKL a Ha) as (k & Ik & Hk).
      pose proof (L3 _ _ _ _ _ _ P1 (GzFpKeepSAU.in_gz_blocksA LB LBL1 FK k Ik)) as (B0 & B1 & B2).
      destruct (sk_tobA k) as [E1 E2]. rewrite E1, E2 in *. lia. }
    assert (XKSH : forall a, bv_unsigned sp - DSK <= a < bv_unsigned sp - Dk -> ~ Xk (shadow_of a)).
    { intros a Ha HX. destruct (XKL _ HX) as (k & Ik & Hk).
      exact (A_OFFSH L RNG1 (ModelA.psa_m st1) _ m1 k a P1 (GzFpKeepSAU.in_gz_blocksA LB LBL1 FK k Ik) ltac:(lia) Hk). }
     
    assert (M8 : (bv_unsigned sp - Dk) mod 8 = 0) by (clear - Y2 HD8; Z.div_mod_to_equations; lia).
    assert (SHK : Dk < DSK -> GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sp - DSK) (DSK - Dk)).
    { intros HLT.
      exact (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - DSK) DSK (bv_unsigned sp - DSK) (DSK - Dk)
               (conj P13 P14) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
    pose proof (@GzDpostSeqAU.gz_call_post_depthA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                  DSK Dk sp tp L RNG1 RNG2 LB LBL1 LBL2 FK Xk lo B m1 m2 st2 d2 fc2
                  HD0 HDK M8 ltac:(lia) S47 Y1 SHK POSTk XKSH) as POSTk2.
     
    pose proof (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST
                  DSK sp tp L RNG RNG1 RNG2 LB LBL LBL1 LBL2 FK X0 Xk lo B m0 m1 m2 st1 st2 d1 d2 fc1 fc2 POST1 POSTk2)
      as TR.
     
    pose proof POST1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LV1 & _) & _).
    pose proof (GzFpKeepSAU.fpk_a_of AHEAPS A_BLKEQ A_PTRND) as FPK.
    pose proof (GzPostFoldAU.gz_win_premiseA AHEAPS aclientS FPK A_FRESH A_FKAP L3 L L RNG RNG1 (ModelA.psa_m st0)
                  (ModelA.psa_m st1) d0 d1 LB LBL LBL1 FK m0 m1 p g0 g1 X0 X0 (bv_unsigned sp) Q1 P1 Q2 Q3 P2 P3 LV1 BK1
                  Z11 SELF1 NEW1 (fun a H => or_introl H) (fun a H => H) ATSP) as PREM.
    pose proof (GzPostFoldAU.gz_call_post_foldA psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                  sys_fpA rt_cellsS glob_shzS aclientS A_NONCL C_HEAP DSK sp tp L RNG LB LBL FK X0 Xk lo m0 st2 d2 m2 LBL2
                  fc2 B RNG2 TR (fun a H => PREM a (XKF a H))) as POSTF.
     
    assert (BK2 : GzCallAU.gz_bkeepA d0 d2 LBL (fun a => X0 a \/ Xf a)).
    { intros x e E0. destruct (BK1 x e E0) as [E1 | W0].
      - destruct (BKk x e E1) as [E2 | W1]; [left; exact E2 | right].
        intros k Hk Hke a Ha. destruct (LV1 k Hk) as [Hk1 | HX];
          [right; exact (W1 k Hk1 Hke a Ha) | left; exact (HX a Ha)].
      - right. intros k Hk Hke a Ha. left. exact (W0 k Hk Hke a Ha). }
    pose proof (GzPostFoldAU.gz_bkeep_foldA aclientS C_HEAP d0 d2 LB LBL FK X0 Xf (bv_unsigned sp) BK2 PREM) as BK3.
     
    assert (MIDK : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d0) = Some e ->
                     ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                     ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
    { intros x e E0 E2. pose proof (sk_ids_ltA _ _ x e Z11 E0) as Hx. apply OLDk; [lia | exact E2]. }
    pose proof (GzKeepTransAU.gz_lkeep_transA AHEAPS A_IDEQ d0 d1 d2 LBL LBL1 LBL2 LB FK L RNG1 (ModelA.psa_m st1) m1
                  LK1 LKk Q2 P2 P1 MIDK) as LK2.
     
    assert (OLD2 : sk_oldkeepA d0 d2).
    { intros x e Hx E2. apply OLD1; [exact Hx|]. apply OLDk; [lia | exact E2]. }
    assert (OWN2 : sk_ownkeepA (gz_blks g0) d0 d2).
    { intros x e NI E0. pose proof (OWN1 x e NI E0) as E1. pose proof (sk_ids_ltA _ _ x e Z11 E0) as Hx.
      apply OWNk; [| exact E1]. intros Hx1. destruct (NEW1 x Hx1) as [Hg | Hf]; [exact (NI Hg) | lia]. }
    assert (MK2 : GzReadSAUW2.blk_mkeepA g0 g2 (bmapA (DState.d_blocks d0) LBL) (bmapA (DState.d_blocks d2) LBL2)).
    { intros b0 I0 I2. destruct (NEWk b0 I2) as [I1 | HF].
      - rewrite (MKk b0 I1 I2). exact (MK1 b0 I0 I1).
      - exfalso. destruct HEAP0 as (_ & HB0 & _). destruct (HB0 b0 I0) as (k & Lk & _).
        pose proof (GzFpKeepSAU.bmapA_key _ _ _ _ Lk) as Kb. apply in_map_iff in Kb.
        destruct Kb as ([y q] & Ey & Hy). cbn [fst] in Ey. subst y.
        destruct Z11 as [F _]. rewrite Forall_forall in F. pose proof (F _ Hy) as Hlt. cbn [fst] in Hlt. lia. }
    assert (SELF2 : gz_self g2 = gz_self g0) by congruence.
    assert (NEW2 : forall b, In b (gz_blks g2) -> In b (gz_blks g0) \/ DState.d_alloc_n d0 <= Z.of_N b).
    { intros b Hb. destruct (NEWk b Hb) as [H1 | H1]; [exact (NEW1 b H1) | right; lia]. }
     
    pose proof POSTk as ((FPKk & MI2 & STK2 & _ & AH2 & _) & _).
    assert (FR2 : rw_cells psegsAUS m2 (SP + - ss_fs S) fr).
    { assert (K : forall a, SP + - ss_fs S <= a < SP + - ss_fs S + Z.of_nat (cells_size fr) ->
                    m2 (Mem.wa a) = m1 (Mem.wa a)
                    /\ (wview psegsAUS m1 (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None)).
      { intros a Ha.
        apply (@GzDpostSeqAU.gz_call_post_stk_sameA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE
                 Dk sp tp L RNG1 RNG2 LB LBL1 LBL2 FK Xk lo B m1 m2 st2 d2 fc2 a POSTk); [lia | lia | |].
        - intros HX. pose proof (XKB a HX). lia.
        - intros HXa. rewrite Y1 in HXa. pose proof (X_BELOW a HXa). lia. }
      apply (GzStateKeepAU.rw_cells_agree_wkA m1 m2 _ fr FR1); [intros a Ha; exact (proj2 (K a Ha)) |].
      intros a Ha. exact (proj1 (K a Ha)). }
    assert (STK2' : stk psegsAUS m2 lo (SP + - ss_fs S)) by (rewrite SPV in STK2; exact STK2).
    destruct sk_img_okA as [I0 I1].
    assert (FIM2 : nrl_fpA RNG2 (ss_fs S) SP).
    { split.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG1 RNG2 _ _ FPKk FI1).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. lia.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG1 RNG2 _ _ FPKk FI2).
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
     
    pose proof REP2 as REP2x. unfold GzReadSAU.repA, GzStateAU.gzrepA in REP2x.
    destruct REP2x as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLK2).
    assert (GFP2 : gz_fpA RNG2 p).
    { destruct Hs2 as (ks & Lks & Aks & Sks).
      pose proof HEAP2 as (_ & HB2 & _).
      assert (SELF : In (gz_self g2) (gz_blks g2)) by (unfold gz_blks; left; reflexivity).
      destruct (HB2 _ SELF) as (k2 & Lk2 & Ik2). rewrite Lks in Lk2. injection Lk2 as <-.
      pose proof (GzFpKeepSAU.in_gz_blocksA LB LBL2 FK ks Ik2) as IKS.
      pose proof (A_FP L RNG2 (ModelA.psa_m st2) _ m2 ks AH2 IKS) as (R1 & R2).
      pose proof (L3 _ _ _ _ _ _ AH2 IKS) as (B0 & _ & _).
      destruct (sk_tobA ks) as [E1 E2]. rewrite E1 in B0.
      rewrite Aks in R1, R2, B0.
      split.
      - apply (ExecF.rng_sub RNG2 p (LibBlkMapA.ab3_size ks)); [exact R1 | lia | lia].
      - apply (ExecF.rng_sub RNG2 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size ks)))); [exact R2 | lia |].
        assert (NS : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size ks))).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (H1 : (p + 248 - 1) / 8 <= (p + LibBlkMapA.ab3_size ks - 1) / 8) by (apply Z.div_le_mono; lia).
          assert (H2 : p / 8 <= (p + 248 - 1) / 8) by (apply Z.div_le_mono; lia).
          rewrite !Z2Nat.id by lia. lia. }
        lia. }
     
    destruct (sk_pre_nextA SP (ss_fs S) tp L RNG LB LBL FK lo B p m0 d0 g0 st0 raC fc0 _ DSK 0 raC st2 d2 m2 LBL2 fc2
                RNG2 PRE0 PIN0 REP0 HEAP0 POSTF ltac:(lia) Z3 ltac:(congruence) ltac:(congruence) ltac:(lia)
                ltac:(lia)) as [_ PIN2].
    unfold sk_coreA.
    refine (conj POSTF (conj BK3 (conj LK2 (conj OLD2 (conj OWN2 (conj MK2 (conj SELF2 (conj NEW2 (conj _ (conj _
             (conj _ (conj REP2 (conj HEAP2 (conj INV2 (conj LOW2 (conj PS2 (conj BND2 (conj F2S2 (conj _ (conj BLK2
             (conj GFP2 PIN2))))))))))))))))))))); [congruence | congruence | lia |].
    exact (conj FR2 (conj STK2' (conj MI2 (conj GEO1 FIM2)))).
  Qed.
End SkipFoldA.
