(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzReadSkipNx LibBlkMapA LibBlkMapKeepA GzStateBlkA GzReadRunL GzRunFacts GzErrorRun GzPathS
  GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzReadPW2 GzOpenS GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcSkipS GzUngetcSkipS2 GzUngetcSkipEofP
  GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzOpenSAU GzStateAU RoLitSAU GzLiftSeqA
  GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLitFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU GzSkipInvAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipLeavesAU.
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

 
Lemma skeof_ret_pcA : forall w : word, bv_unsigned w mod 2 = 0 -> ret_pc w = w.
Proof.
  intros w H. pose proof (bv_unsigned_in_range _ w) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R.
  rewrite <- (Z_to_bv_bv_unsigned w). apply ret_pc_even; [lia | exact H].
Qed.



Lemma skeof_error_ghostA : forall (d : DSA) (g : gzst) (err : Z) (s : list Z) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err (Some s) (ZHooksS.gs0 d) = Prog.MRet (a, gh') ->
  ZHooksS.gs_sys gh' = DslZlibS.zt_sys (DState.d_t d)
  /\ (ZHooksS.gs_errno gh' = DslZlibS.zt_errno (DState.d_t d) \/ ZHooksS.gs_errno gh' = DslZlibS.ENOMEM).
Proof.
  intros d g err s a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; cbn in E;
    repeat (match type of E with context [if ?c then _ else _] => destruct c end; cbn in E);
    try (unfold ZIface.sbind, ZHooksS.tramp_alloc in E; cbn in E;
         match type of E with context [if ?c then _ else _] => destruct c end; cbn in E);
    injection E as Ea Eg; subst gh'; cbn; (split; [reflexivity| first [left; reflexivity| right; reflexivity]]).
Qed.

Section SkipEofA.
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

  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

  Definition diagnostic : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : ModelA.PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = ZIface.Z_BUF_ERROR ->
      bv_unsigned a2<=SHB -> In (bv_unsigned a2,GzReadM.msg_unexpected_eof) RoLitSAU.gz_ro_lits ->
      (forall a, GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a -> AddrAUS.img_hi<=a) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SAU GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (@GzOpenSAU.gz_error_zA rc RESV g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) d) st
        (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
           rt_cellsS glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
           L RNG LB LBL FK lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).

  Hypothesis ERRD : diagnostic.
  Hypothesis DE0 : 0 < GZERROR_DEPTH_SAU. Hypothesis DE8 : GZERROR_DEPTH_SAU mod 8 = 0.
  

  Hypothesis A_ABOVE : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
   
  Hypothesis PRE : forall Si, sk_pre_stmtA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU
    GZERROR_DEPTH_SAU LOCPS Si.
  Hypothesis FOLD : forall Si, sk_fold_stmtA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
    errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SAU
    GZERROR_DEPTH_SAU LOCPS Si.

   
  Lemma sk_eofmsg_turnA : forall Si, sk_eofmsg_turn_stmtA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
    GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS Si.
  Proof.
    intros Si. unfold sk_eofmsg_turn_stmtA.
    intros f n' SP lo B p tp gp x1 x2 raC L RNG LB LBL FK fr m0 d0 g0 st0 fc0 st d m LBL1 fc RNG1 g
      t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F K HF ENT CUR HV HEOF HAV HW HER KC.
    pose proof ENT as ENT'.
    destruct ENT' as (PCS & EVF & EVE & FRp & PRE0 & LP0 & APART & REP0 & HEAP0 & LIT & _).
    destruct CUR as (CORE & TKP & SKP & NX).
    pose proof CORE as (POST0 & BK0 & LK0 & OK0 & OW0 & MK0 & SELF0 & NEW0 & SC0 & CF0 & AL0 & REP & HEAP & INVg & LOW
                        & PSK & PSB & F2S & MID & GB & GFP & LPIN).
    pose proof INVg as (RH & RW & MO & _).
    pose proof F2S as (F2 & SWd & ERd).
    pose proof PRE0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & ANT0 & _)).
    pose proof (GzReadSkipW.psiL_range g) as PR.
     
    assert (PSI : 1 <= GzReadRunL.gz_psiL g).
    { apply (GzReadSkipW.psiL_eofmsg g (conj (conj RH MO) RW)).
      - rewrite HAV. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction| reflexivity].
      - rewrite HW, HER, !Z.eqb_refl. reflexivity. }
     
    assert (TKB : DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2 ^ 31).
    { clear - TKP PSI ANT0 PR. unfold GzOpenS.GZERROR_TICKS. unfold GzReadPW2.GZFETCH_TICKS_W in ANT0. lia. }
    pose proof (PRE Si SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g GZERROR_DEPTH_SAU
                  GzOpenS.GZERROR_TICKS (wz (ss_rete Si)) ENT CORE (conj DE0 (Z.le_max_r _ _)) EVE TKB) as HPRE.
    pose proof HPRE as ((HA1 & LR1 & ND1 & _ & _ & _ & _ & _ & _ & MI1 & _ & GL1 & _ & _ & FP01 & _)
                        & (_ & _ & _ & _ & _ & _ & _ & AN1 & ANT1 & _ & IDS1 & _)).
    destruct FP01 as (_ & _ & RIMG & RSHI).
    assert (AN1' : DState.d_alloc_n d + 1 < 2 ^ 31) by (clear - ANT1; unfold GzOpenS.GZERROR_TICKS in ANT1; lia).
     
    pose proof REP as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hbn & Hmd & Hap & Hblk).
    pose proof HEAP as (HND & HIN & HID).
    assert (SELFB : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    assert (PIMG : AddrAUS.img_hi <= p).
    { pose proof Hs as (ks & Lks & Aks & Sks). destruct (HIN _ SELFB) as (k & Lk & Ik).
      rewrite Lks in Lk. injection Lk as <-.
      pose proof (A_ABOVE L RNG1 _ _ m _ HA1 (GzFpKeepSAU.in_gz_blocksA LB LBL1 FK ks Ik)) as HA.
      change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr ks) in HA. lia. }
    assert (IMGHI : 0 < AddrAUS.img_hi <= 2 ^ 46)
      by (split; [apply Z.ltb_lt | apply Z.leb_le]; vm_compute; reflexivity).
    pose proof GB as (GAL & GSZ & GRV).
    assert (P47 : p + 248 <= 2 ^ 47) by (clear - GRV; unfold amem_rng, SHB in GRV; lia).
    assert (UP : bv_unsigned (wz p) = p) by (apply unsigned_lit; lia).
     
    assert (MSGF : forall b a, gz_msg_freed g = Some b ->
                     GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL1) [b] a ->
                     exists km, bmapA (DState.d_blocks d) LBL1 b = Some km /\ In km (LB ++ LBL1)
                       /\ LibBlkMapA.ab3_addr km <= a < LibBlkMapA.ab3_addr km + LibBlkMapA.ab3_size km
                       /\ In b (gz_blks g) /\ b <> gz_self g).
    { intros b a EF (b' & k & [<- | []] & Lk & Hk).
      unfold gz_msg_freed in EF. destruct (gz_msg g) as [| bm sm] eqn:EM; [discriminate|].
      match type of EF with context [if ?c then _ else _] => destruct c end; [discriminate|].
      injection EF as Eb. subst bm.
      pose proof (GzStateP.in_owned_msg g b sm EM) as IO.
      assert (IB : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact IO).
      pose proof (GzStateAU.owned_not_selfA _ g p b Hap Hs IO) as NE.
      destruct (HIN b IB) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. exact (conj Lk (conj Ik' (conj Hk (conj IB NE)))). }
     
    assert (XgF : forall a, GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL1) p g a ->
                            GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL1) p g a).
    { intros a [H | [H | (b & EF & HB)]]; [left; lia | left; lia |].
      destruct (MSGF b a EF HB) as (km & Lkm & _ & Hk & IB & NE).
      right. exists b, km. exact (conj IB (conj NE (conj Lkm Hk))). }
    assert (XgI : forall a, GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL1) p g a -> AddrAUS.img_hi <= a).
    { intros a [H | [H | (b & EF & HB)]]; [lia | lia |].
      destruct (MSGF b a EF HB) as (km & _ & Ikm & Hk & _).
      pose proof (A_ABOVE L RNG1 _ _ m _ HA1 (GzFpKeepSAU.in_gz_blocksA LB LBL1 FK km Ikm)) as HA.
      change (AddrAUS.img_hi <= LibBlkMapA.ab3_addr km) in HA. lia. }
     
    destruct (GzLitFactsAU.gz_lit_factsA (ss_str Si) GzReadM.msg_unexpected_eof m LIT MI1)
      as (_ & _ & SP0 & _ & _ & _ & SLO & SHI & _).
    pose proof (@ATOP_lo rc) as ALO.
    assert (USTR : bv_unsigned (wz (ss_str Si)) = ss_str Si) by (apply unsigned_lit; lia).
     
    assert (HEAPL : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL1) g LBL1).
    { split; [exact HND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)]. }
     
    set (R := ss_tail Si p x1 x2).
    pose proof (ERRD (wz (ss_rete Si)) (wz (SP - ss_fs Si)) gp tp t0 t1 t2 (r_s0 R) (r_s1 R) (wz p) (wz (-5))
                  (wz (ss_str Si)) a3 a4 a5 a6 a7 (r_s2 R) (r_s3 R) (r_s4 R) (r_s5 R) (r_s6 R) (r_s7 R) (r_s8 R) (r_s9 R)
                  (r_s10 R) (r_s11 R) t3 t4 t5 t6 F fc L RNG1 m st d LB LBL1 FK p g lo B UP ltac:(lia) ltac:(vm_compute; reflexivity)
                  ltac:(rewrite USTR; clear -SLO SHI; unfold SHB in *;lia) ltac:(now rewrite USTR) XgI
                  (GzReadM.gz_rhinv_path g RH) REP HEAPL LPIN HPRE) as HE0.
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) (gz_blks g) MO
                  (Permutation_refl _)) as RLE.
    specialize (RLE ltac:(intros s Es b; injection Es as <-; pose proof (GzReadM.gz_rhinv_path g RH) as PC1;
      unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1;
      apply GzWriteRunPf.req_okT_of_bool; unfold gz_msg_size; rewrite GzUngetcSkipEofP.skeof_msg_len;
      apply andb_true_intro; split; apply Z.leb_le; clear - PC1; lia)).
    destruct (RLE (ZHooksS.gs0 d) SWd) as (gr & gh3 & es3 & E3 & _).
    pose proof (skeof_error_ghostA d g ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof gr gh3 E3) as (GS3 & GE3).
    pose proof (GzRunFacts.gz_runLd_of_runL 1 1 ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof)) (gz_blks g)
                  _ RLE) as RLd.
    pose proof (GzSkipLeavesAU.sk_leavesA RESV RNG1
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                  (fun _ : gzst => 1) 1 (gz_blks g) _ d st _ _ RLd SWd AN1 ltac:(intros a'; cbv beta; lia) HE0) as HE1.
    pose proof (GzSkipLeavesAU.sk_leaves_blkA RESV RNG1
                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                  (fun _ : gzst => 1) 1 (gz_blks g) _ d st _ _ RLd SWd AN1 ltac:(intros a'; cbv beta; lia) ND1
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)) HE1) as HE2.
    pose proof (GzSkipLeavesAU.implMDA_leavesA gzst RNG1
                  (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                     (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))) d st _ _ _
                  HE2 (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD RESV) ModelA.afreeD gzst ZHooksD.G0
                         (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                         d gr gh3 E3)) as HE3.
     
    refine (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1 gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
              (fun g1 _ => GzUngetcSkipS2.eof_after g1) d 1 1 0 0 (gz_blks g)
              (fun g2 kept => Permutation (gz_blks g2) kept
                              /\ exists alloc, g2 = gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)
              (fun g2 => gz_blks g2) (fun _ _ _ => True) st _ K _ SWd RLE _ _ HE3 _).
    - intros g2 kept _. unfold GzUngetcSkipS2.eof_after. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros g2. unfold GzUngetcSkipS2.eof_after. apply GzRunFacts.gz_lfr_ret.
    -  
      intros g2 d2 st2 RNG2 ms2 Q1H.
      destruct Q1H as (((POST & S3 & C3 & A3 & _) & FR3 & DR3 & (kept & (PK & alloc & EA3) & GR3))
                       & (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)).
      cbn [fst snd] in *. cbv beta in A3.
      revert EA3. subst g2. intros EA3.
      unfold GzOpenSAU.gz_error_postDA, GzOpenSAU.gz_error_postCA in POST.
      destruct POST as (F' & fc' & FEQ & (v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe & LKPe)).
      subst ms2.
      rewrite (skeof_ret_pcA (wz (ss_rete Si)) EVE).
      pose proof (GzUngetcSkipEofP.skeof_err_fields g alloc) as (FHV & FEOF & FAV & FPOS & FSK & FFD & FSELF).
      rewrite <- EA3 in FHV, FEOF, FAV, FPOS, FSK, FFD, FSELF.
      pose proof CPe as ((_ & _ & _ & _ & AH2 & LR2 & _) & _).
       
      assert (F2S2 : GzReadSAUW2.rd_f2sA gr d2).
      { unfold GzReadSAUW2.rd_f2A in F2. split; [| split].
        - unfold GzReadSAUW2.rd_f2A. intros HD. rewrite SYS2, GS3, FFD in HD. rewrite SYS2, GS3. exact (F2 HD).
        - rewrite SYS2, GS3. exact SWd.
        - rewrite ERR2. destruct GE3 as [E|E]; rewrite E; [exact ERd| unfold DslZlibS.ENOMEM; lia]. }
       
      assert (BKF : GzCallAU.gz_bkeepA d d2 LBL1 (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL1) p g)).
      { intros x e Hx. destruct (BKe x e Hx) as [E|W]; [left; exact E| right].
        intros k Hk He a Ha. exact (XgF a (W k Hk He a Ha)). }
      assert (OLD : sk_oldkeepA d d2).
      { intros x e Hx Hl. destruct (FR3 x e Hl) as [H|H]; [exact H| lia]. }
      assert (OWN : sk_ownkeepA (gz_blks g) d d2).
      { intros x e NI Hl. destruct (DR3 x e Hl) as [H|H]; [exact H| contradiction]. }
      pose proof HEAPe as (NDe & HINe & HIDe).
       
      assert (MK : GzReadSAUW2.blk_mkeepA g gr (bmapA (DState.d_blocks d) LBL1) (bmapA (DState.d_blocks d2) LBL2)).
      { intros b0 I0 I2.
        destruct (HIN b0 I0) as (k & Lk & _). destruct (HINe b0 I2) as (k2 & Lk2 & Ik2).
        pose proof (LibBlkMapKeepA.bmapA_lookup _ _ b0 k LR1 Lk) as E1.
        pose proof (LibBlkMapKeepA.bmapA_lookup _ _ b0 k2 LR2 Lk2) as E2.
        assert (LT : Z.of_N b0 < DState.d_alloc_n d).
        { pose proof (GzLiftSeqP.gzl_lookup_in b0 _ _ E1) as Ix.
          pose proof (proj1 (Forall_forall _ _) (proj1 IDS1) _ Ix) as Hx. cbn [fst] in Hx. exact Hx. }
        pose proof (OLD b0 _ LT E2) as E21. rewrite E1 in E21. injection E21 as Ep Es.
        assert (IK : In k LBL2).
        { apply (LKe b0 _ k E1); [rewrite E2, Ep, Es; reflexivity | exact Lk]. }
        pose proof (A_IDEQ L RNG2 _ _ m2 k k2 AH2 (GzFpKeepSAU.in_gz_blocksA LB LBL2 FK k (in_or_app _ _ _ (or_intror IK)))
                      (GzFpKeepSAU.in_gz_blocksA LB LBL2 FK k2 (in_or_app _ _ _ (or_intror Ik2))) Ep) as EK.
        rewrite Lk, Lk2, EK. reflexivity. }
       
      assert (NEW : forall b, In b (gz_blks gr) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. exact (GR3 b (Permutation_in _ PK Hb)). }
      assert (HEAP2 : GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d2) LBL2) gr (LB ++ LBL2)).
      { split; [exact NDe|]. split; [| exact HIDe].
        intros b Hb. destruct (HINe b Hb) as (k & Hk & Ik). exists k. split; [exact Hk| apply in_or_app; right; exact Ik]. }
       
      pose proof (FOLD Si SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g GZERROR_DEPTH_SAU
                    (GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL1) p g) st2 d2 m2 LBL2 fc' RNG2 gr
                    ENT CORE DE0 (Z.le_max_r _ _) DE8 XgF CPe BKF LKe OLD OWN MK FSELF NEW SCH2 CFG2
                    ltac:(lia) ltac:(lia) REPe HEAP2
                    ltac:(rewrite EA3; apply GzUngetcSkipEofP.skeof_inv_error; exact INVg)
                    ltac:(rewrite EA3; apply GzUngetcSkipEofP.skeof_lowU; exact LOW)
                    ltac:(rewrite FPOS, FSK; exact PSK) ltac:(rewrite FPOS, FSK; exact PSB) F2S2) as CORE2.
      apply (KC st2 d2 m2 LBL2 fc' RNG2 gr v0 v1 v2 va0 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F' CORE2).
      + lia.
      + rewrite FHV. exact HV.
      + rewrite FEOF. exact HEOF.
      + rewrite FAV. exact HAV.
  Qed.
End SkipEofA.
