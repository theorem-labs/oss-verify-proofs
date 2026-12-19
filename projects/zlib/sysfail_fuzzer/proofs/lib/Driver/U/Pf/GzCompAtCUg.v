(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf LibBlkMap GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzDpostSeqP ZliftSeqDP ZliftSKitP GzKeepSeqP
  GzFpResultP GzRpresFreshP GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRepsC GzWriteAtSU GzWriteAtSUc GzCompAtCU GzHandleSU
  RMalloc_iface RMalloc_ifaceP RMallocTree GzReadFrameHU GzRpresFreshU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU GzCompGenU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC1U GzZrC1bU GzZrC5U GzZrC5dU GzZrC8mU GzZrC9aU GzZrC9hU GzZrC0fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation blk := MallocBlocks.block.
#[local] Abbreviation DEFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation Lof d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.
Module CG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompGenU.

 
Lemma wok_gpat_sizedU : forall g a, gz_wok g -> gz_size g <> 0 -> gz_next_in g = GpAt a -> a = 0.
Proof.
  intros g a W S E. unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HN).
  destruct (HN S) as (_ & _ & HP & _).
  destruct HP as [(_ & [HAt|(q & Hq & _)])|(q & Hq & _)]; congruence.
Qed.

 
Section GzCompBridgeUC.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list blk -> mem -> Prop.
  Variable rpresS : list blk -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list blk -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list blk -> N -> option blk.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list blk -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation Lofv d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation whandle_c := (GzWriteS.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Lemma whc_size0 : forall m d LBL p g, whandle_c m d LBL p g -> gz_size g = 0 -> whandle m d LBL p g.
  Proof.
    intros m d LBL p g (HM & HR & HH & (W & C) & HI) Hs0.
    refine (conj HM (conj HR (conj HH (conj (conj _ C) HI)))).
    split; [| exact (proj2 W)].
    apply (GzWokC.gz_wokc_wok g (proj1 W)). intros Hn. exfalso. exact (Hn Hs0).
  Qed.

   
  Lemma zcomp_at5U_of_c : forall D T,
    @GzWriteAtSUc.zcomp_at5U_c rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
      gz_defrep gz_infrep D T ->
    @GzWriteAtSU.zcomp_at5U rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
      gz_defrep gz_infrep D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 HFL HW HE1 HE2 PRE.
    pose proof HW as (_ & _ & _ & (WW & _) & _).
    apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 HFL (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW)).
    - intros a Ea Pa. exfalso. exact (GzZrC0fU.wok_gpat0 g a (proj1 WW) Ea Pa).
    - intros S a Ea _. exact (wok_gpat_sizedU g a (proj1 WW) S Ea).
    - exact HE2.
    - exact PRE.
  Qed.
End GzCompBridgeUC.

 
Definition ZCOMPUC {rc : runConstT} (D T : Z) : Prop :=
  @GzWriteAtSUc.zcomp_at5U_c rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU DEFU INFU D T.

Local Ltac hp_leaf WH STR AV Ein Eout Hs0 :=
  first [ exact WH
        | (intros _; exact STR)
        | exact AV
        | (intros ? ? Hx; rewrite Ein in Hx; discriminate)
        | (intros ? ? Hx; rewrite Eout in Hx; discriminate)
        | (intros ? _ Hx; exfalso; exact (Hx Hs0))
        | (intros ? ? ? ? Hx; rewrite Ein in Hx; discriminate) ].
Local Ltac hp_tree WH STR AV Ein Eout Hs0 :=
  first [ hp_leaf WH STR AV Ein Eout Hs0
        | (split; [hp_tree WH STR AV Ein Eout Hs0 | hp_tree WH STR AV Ein Eout Hs0]) ].

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Spec Ubsan.

Section GzCompAtCU.
  Context {rc : runConstT}.
  Variables (D T Di Ti Db Tb : Z).
  Hypothesis HINITU : GzZrC0fU.ZINITU Di Ti.
  Hypothesis HBODYUC : @GzCompAtCU.zcomp_body_at5U_c rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU DEFU INFU Db Tb.
  Hypothesis HB : 0 <= Di /\ Di + 96 <= D /\ 0 <= Db /\ Db <= D /\ 0 <= Ti /\ Ti <= T /\ 0 <= Tb /\ 7 + Tb <= T.

  Theorem compress_link : GzipCompress.Spec.contract (GzipCompress.Ubsan.image D T).
  Proof using HB HBODYUC HINITU.
    apply (GzipCompress.Ubsan.lift D T). change (ZCOMPUC D T).
    destruct HB as (HDi0 & HDi & HDb0 & HDb & HTi0 & HTi & HTb0 & HTb).
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush ext lo B Ha0 Ha1 HFL HW HE1 HAt0 HE2 PRE.
    assert (Ea0 : a0 = wz p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    change (GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B) in PRE.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (GzZrC1bU.zcpre_mem D T m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH & LR0 & ND0 & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (Etp & HSP16 & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _ & IDS0).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof HS as (k & Ek & Eka & Hks).
    pose proof HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (_ & _ & Hbel).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                  ltac:(apply in_or_app; right; exact Ik')) as (A0 & A16 & _).
    assert (HPTR : GzHandleSU.gz_ptrU p) by (unfold GzHandleSU.gz_ptrU; clear - A0 A16 Eka; lia).
    assert (P8 : p mod 8 = 0) by (clear - A16 Eka; lia).
    assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
    assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
    assert (HLS : lo + 96 <= bv_unsigned sp) by (clear - Hlo HDi HDi0; lia).
    assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (PSP : p + 248 <= lo) by (clear - Eka Hks Hbel HAT; lia).
    pose proof (GzWalkKitP.gzk_cells_nth PS m p _ 7 Hc ltac:(cbn; lia)) as C40.
    cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in C40.
    cbn [Nat.add] in C40.
    pose proof (proj1 (proj1 Hwh)) as WK.
    assert (HSR : -2^31 <= gz_size g < 2^31).
    { unfold GzWokC.gz_wokc in WK. destruct WK as (_ & HW8 & HW2 & _ & _ & _ & _ & _ & HZ0 & HNZ).
      destruct (Z.eq_dec (gz_size g) 0) as [E0|E0]; [rewrite E0; lia|].
      destruct (HNZ E0) as (Eszw & _). clear - Eszw HW8 HW2. lia. }
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0 | Hsn].
    -  
      pose proof (whc_size0 GzCallConcU.gzc_bmapU DEFU INFU m d LBL p g HW Hs0) as HWs.
      change (GzZrC0U.ZWH m d LBL p g) in HWs.
      pose proof WK as WK'. unfold GzWokC.gz_wokc in WK'.
      destruct WK' as (_ & HW8 & HWw2 & _ & _ & _ & _ & _ & HSZ0 & _).
      destruct (HSZ0 Hs0) as (Ein & Eout & _ & Eav).
      assert (Eext : ext = []) by (apply HE2; right; exact Eav). subst ext.
      pose proof HWs as (_ & _ & _ & Hwhs & _).
      pose proof (proj1 Hwhs) as WW.
      pose proof (CG.cg_sys_wf D T m st d LB LBL ra sp tp fc lo B PRE) as SW.
      pose proof (CG.cg_state_listed m d LBL p g HWs) as HSL.
      assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a /\ a < ATOP).
      { intros a Ha. destruct (CG.cg_fp_listed d LBL p g a HSL Ha) as (k0 & Hk0 & Hka).
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k0 RH ltac:(apply in_or_app; right; exact Hk0))
          as (H0 & _ & H2).
        clear - Hka H0 H2. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g [] flush d) st
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (CG.comp_pro_w _ sp lo p (gz_size g) m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 MI ST ltac:(lia) Hp ltac:(lia) P8 HSR (or_introl PSP) C40).
      intros m1 j MU1 WM1 MI1 ST1 FR1.
      rewrite Hs0.
      apply (CU.cp_sz0 _ p m1 F fc ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6).
      apply evt_done.
      assert (HW1 : GzZrC0U.ZWH m1 d LBL p g).
      { apply (CG.cg_zwh_agree m m1 d LBL p g HWs WM1). intros a Ha.
        destruct (FPB a Ha) as (H0 & H2).
        apply MU1. rewrite (CG.cg_wa_val a ltac:(clear - H0 H2 AH; lia)). cbn [outside].
        split; [clear - H2 HAT HLS; lia| exact I]. }
      assert (PREI : GzZrC0U.ZCPRE Di Ti m1 st d LB LBL (wz CU.CP_50) (wz (bv_unsigned sp + -96)) tp fc lo B).
      { replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        apply (CG.zpre_push96 D T Di Ti m m1 st d LB LBL ra _ sp tp fc lo B PRE HDi0 HDi ltac:(lia)
                 ltac:(clear - Hbud HTi; lia) CG.cg_ra50_even).
        - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact MU1.
        - exact WM1.
        - exact MI1.
        - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST1. }
      apply (CG.comp_init_seq g flush d st _ _
               (GzWriteS.gz_w_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU
                  GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                  GzZrC0U.ZWH (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp (wz p) s1 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  LB LBL lo B p m1 g d) WW Hs0 HFL SW).
      { exact (HINITU (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 (wz p) a1 a2 a3 a4 a5 a6 a7 a1
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g lo B ltac:(apply unsigned_lit; lia)
                 HPTR HW1 Hs0 PREI). }
      intros r g1 es d1 st1 ms1 WR R01 R0 RAV EV NT ALN ESC ECF SW1 Q1H.
      unfold GzWriteS.gz_w_post in Q1H. cbv beta iota in Q1H.
      destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m2
                       & LBL2 & Ems & CPI & BKI & LKI & HW2).
      subst ms1. rewrite CG.cg_ret50.
      pose proof WR as (WW1 & PW & ESELF & _). cbn [snd] in WW1, PW, ESELF.
      assert (Espk : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; lia).
      pose proof CPI as CPI0. destruct CPI0 as [DPI [_ [NDI IDI]]].
      destruct DPI as (MI2 & ST2 & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
      rewrite Espk in ST2, RP2.
      assert (FR2 : rw_cells PS m2 (bv_unsigned sp + -96) (CG.cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { apply (CG.cg_frame_kept sp tp lo (LB ++ LBL) (gzfp (Lof d LBL) p g) m1 m2 j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                 HAT HLS HSH Etp RP2).
        - intros a Ha. destruct (FPB a Ha) as (_ & H2). clear - H2 HAT HLS. lia.
        - exact FR1. }
      assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7).
      { rewrite ALN. unfold GzRunFacts.gz_tick_end.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - Han Hbud NT HTb HTb0; lia).
        clear - NT. lia. }
      assert (MU1' : Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1)
        by (replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact MU1).
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                                        (fun hk => CG.ck flush (r, g1) hk) d1) st1
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      destruct R01 as [Er | Er]; subst r.
      +  
        apply (CU.cp_iok _ 0 m2 F' fc' (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz p) s1 a1' a2' a3'
                 a4' a5' a6' a7' a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ltac:(lia) ltac:(lia)).
        apply evt_done.
        destruct (R0 eq_refl) as (Esz1 & _).
        assert (Hsn1 : gz_size g1 <> 0) by (rewrite Esz1; clear - HW8; lia).
        rewrite Eav in RAV.
        refine (GzZrC5U.zliftS_run_eq _ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                  d1 st1 _ _ _ _); [reflexivity|].
        assert (CPsp : GzZrC1U.ZCPOSTC sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m2 LBL2 fc' B).
        { apply (GzZrC9aU.zpost_wf D T m st d LB LBL ra sp (wz (bv_unsigned sp + -96)) tp fc fc' lo B m1 m2 m2
                   (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g) st1 d1 LBL2 PRE).
          - rewrite Espk. lia.
          - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
          - exact WM1.
          - exact CPI.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI2.
          - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as STK.
            cbn [CG.cfr cells_size csize] in STK.
            replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
              with (bv_unsigned sp) in STK by lia.
            exact STK.
          - intros a Ha. left. exact Ha. }
        assert (PREB : GzZrC0U.ZCPRE Db Tb m2 st1 d1 LB LBL2 ra sp tp fc' lo B).
        { apply (GzZrC9aU.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (gzfp (Lof d LBL) p g) st1 d1 m2 LBL2 fc'
                   PRE CPsp).
          - intros a Ha. exact (CG.cg_in_blks_app_l LB LBL a (CG.cg_fp_listed d LBL p g a HSL Ha)).
          - exact HDb.
          - exact Hra.
          - exact ESC.
          - exact ECF.
          - exact (proj1 TK).
          - clear - TK Hbud HTb. lia. }
        pose proof (GzZrC9hU.zwh_blks m2 d1 LBL2 p g1 HW2) as (NDO & INC).
        assert (HB1 := HBODYUC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz CU.CP_50) t0' t1' t2' s1 (wz 0)
                   a1' a2' a3' a4' a5' a6' a7' a1 (wz (-1)) s4 s5 s6 s7 s8 s9 t3' t4' t5' t6'
                   F' fc' m2 m2 j st1 d1 LB LBL2 p g1 flush [] lo B Ha1 HFL
                   (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW2) Hsn1
                   (fun a _ Hav => False_ind _ (Z.lt_irrefl 0 ltac:(rewrite RAV in Hav; exact Hav)))
                   (fun a Ea _ => wok_gpat_sizedU g1 a (proj1 WW1) Hsn1 Ea)
                   (fun _ => eq_refl) PREB
                   (Frame.munch_refl _ _) (wmono_refl _ _) MI2 ST2 FR2).
        unfold GzWriteS.gz_comp_z in HB1.
        pose proof (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free PS _ ZHooksD.G0
                      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                      GzCompRunPf.ntk 1 d1 (gz_blks g1) (GzCompRunPf.rc_rel g1 (gz_blks g1)) 1 st1 _ _
                      (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 HFL Hsn1 (Permutation_refl _))
                      SW1 GzCompRunPf.ntk_le1 NDO INC NDI (proj1 IDI) ltac:(clear - TK Han; lia)
                      ltac:(clear - TK Hbud HTb HTb0; lia) HB1) as HB2.
        apply (implM_mono PS _ _ _ _ _ HB2).
        intros [[[r' g'] ext'] d'] st' ms' [HP OK]. cbn [snd] in OK.
        unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HP |- *. cbv beta iota in HP |- *.
        destruct HP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F'' & fc'' & m' & LBL'
                        & Ems' & CPB & BKB & LKB & HPB).
        destruct HPB as (WHc' & _ & STR' & AV' & _).
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F'', fc'', m', LBL'.
        split; [exact Ems'|].
        assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
        { intros b Hb. apply (Permutation_in _ PW) in Hb.
          exact (GzZrC5dU.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b Han ltac:(clear - NT Hbud HTb HTb0; lia) EV Hb). }
        assert (FPY : forall a, gzfp (Lof d1 LBL2) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha.
          destruct (GzFpResultU.gz_fp_keepU st1 d d1 LB LBL LBL2 m2 p g g1 (gzfp (Lof d LBL) p g) RH2 LR0 ND0 LR2 NDI
                      LV2 BKI IDS0 ESELF BREL a Ha) as [H1|[H1|H1]];
            [left; exact H1| left; exact H1| right; exact H1]. }
        split; [| split; [| split]].
        * apply (GzZrC1U.cpost_shrink sp tp LB LBL LBL' (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) lo B m m' st' d'
                   fc'' (GzZrC1U.cpost_trans sp tp LB LBL LBL2 LBL' _ _ lo B m m2 m' st1 st' d1 d' fc' fc'' CPsp CPB)).
          intros a Ha. destruct (FPY a Ha) as [He|Hn]; [left; exact He| right]. split.
          -- apply (GzRpresFreshU.gz_rclient_freshU st1 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a RH2).
             ++ exact (CG.cg_in_blks_app_l LB LBL2 a
                         (CG.cg_fp_listed d1 LBL2 p g1 a (CG.cg_state_listed m2 d1 LBL2 p g1 HW2) Ha)).
             ++ exact Hn.
             ++ destruct (CG.cg_fp_listed d1 LBL2 p g1 a (CG.cg_state_listed m2 d1 LBL2 p g1 HW2) Ha) as (k0 & Hk0 & Hka).
                destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k0 RH2
                            ltac:(apply in_or_app; right; exact Hk0)) as (_ & _ & H2).
                clear - Hka H2 HAT HLS. lia.
          -- intros HL. apply Hn. exact (CG.cg_in_blks_app_l LB LBL a HL).
        * exact (CG.cg_bkeep_comp d d1 d' LB LBL LBL2 (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) BKI LV2 BKB FPY).
        * assert (NDL2 : List.NoDup (map blk_id LBL2)).
          { pose proof (GzBmapLawsInstP.rheap_nodup_U st1 (LB ++ LBL2) m2 RH2) as NDA.
            rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
          exact (GzKeepSeqP.gz_lkeep_trans d d1 d' LBL LBL2 LBL' LKI LKB OK (proj1 IDS0) (proj1 TK) LR0 LR2 NDL2).
        * assert (AVg : gz_avail_in g' <= gz_avail_in g) by (clear - AV' RAV Eav; lia).
          hp_tree WHc' (STR' HW2) AVg Ein Eout Hs0.
      +  
        apply (CU.cp_ierr _ m2 F' fc' (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz p) s1 a1' a2' a3'
                 a4' a5' a6' a7' a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6').
        apply evt_done.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g1, []) d1 st1 _ _)).
        unfold DslMonad.retD. apply implM_ret.
        unfold GzWriteS.gz_c_post_c. cbv beta iota.
        apply (CG.comp_exit _ D T m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 (gzfp (Lof d LBL) p g) (-1) g1 m2 st1 d1 LBL2 fc' (wz CU.CP_50) t0' t1' t2' (wz p) s1 (wz (-1))
                 a1' a2' a3' a4' a5' a6' a7' a1 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6' F'
                 PRE ltac:(lia) MU1' WM1 CPI FR2 (fun a Ha => or_introl Ha) BKI LKI).
        assert (AVg : gz_avail_in g1 <= gz_avail_in g) by (clear - RAV; lia).
        pose proof (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW2) as HW2c.
        hp_tree HW2c HW2 AVg Ein Eout Hs0.
    -  
      assert (PREb : GzZrC0U.ZCPRE Db Tb m st d LB LBL ra sp tp fc lo B).
      { exact (GzZrC9aU.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m LBL fc PRE
                 (GzZrC1bU.cpost_refl D T m st d LB LBL ra sp tp fc lo B (fun _ => False) PRE ltac:(lia))
                 (fun a H => False_ind _ H) HDb Hra eq_refl eq_refl (Z.le_refl _) ltac:(clear - Hbud HTb HTb0; lia)). }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g ext flush d) st
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (CG.comp_pro_w _ sp lo p (gz_size g) m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 MI ST ltac:(lia) Hp ltac:(lia) P8 HSR (or_introl PSP) C40).
      intros m' j MU WM MI' ST' FR.
      apply (CU.cp_sznz _ (gz_size g) m' F fc ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 a1 a2 a3 a4 a5 a6
               a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HSR Hsn).
      apply evt_done.
      exact (HBODYUC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 s1 (wz (gz_size g))
               a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 F fc m m' j st d LB LBL p g flush ext lo B
               Ha1 HFL HW Hsn HE1 (HAt0 Hsn) HE2 PREb MU WM MI' ST' FR).
  Qed.

  Theorem zcomp_at5U_c_general : ZCOMPUC D T.
  Proof using HB HBODYUC HINITU.
    exact (GzipCompress.Ubsan.lower D T compress_link).
  Qed.
End GzCompAtCU.
