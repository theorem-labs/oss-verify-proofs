(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Results.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA ZliftSKitA GzWriteDSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLeafPfA GzWriteFPfA GzWriteIdleWalkA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

Section GzWriteIdleA.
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
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzStateA.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation whandleA := (GzWriteSA.gz_whandleA gz_defrep gz_infrep).
  #[local] Abbreviation ahandleA := (GzWriteSA.gz_ahandleA gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation w_postA :=
    (@GzWriteSA.gz_w_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation GZWD :=
    (GzWriteSA.GZWRITE_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation GZFD :=
    (GzWriteSA.GZWRITEF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

   
  Hypothesis HDW : GzWriteDSA.GZWRITE_FRAME_A <= GZWD.
  Hypothesis HDF : GzWriteDSA.GZWRITEF_FRAME_A <= GZFD.
   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis L6 : GzCallA.GZA_RT_SHBASE psegsAS rt_cellsS.
  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.
   
  Hypothesis LPOS : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
    AHEAPS L RNG s LBs m -> In b LBs -> 0 < ABase.ab_addr b.
   
  Hypothesis RHF : forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (lo sp : Z),
    gz_rhinv m L p g -> ATOP <= lo -> chg lo sp m m' -> gz_rhinv m' L p g.

   
  Lemma gzwi_handle_posA : forall (D TICKS : Z) L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) -> 0 < p.
  Proof.
    intros D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    destruct Hpre as [(P1 & _) _].
    unfold GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (INB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    assert (R : 0 < LibBlkMapA.ab3_addr k) by exact (LPOS _ _ _ _ _ _ P1 INB).
    rewrite Hka in R. exact R.
  Qed.

   
  Lemma gzwi_in_heap_app : forall (L : N -> option ablk3) (g : gzst) (LB LBL : list ablk3),
    GzStateBlkA.gz_in_heapA L g LBL -> GzStateBlkA.gz_in_heapA L g (LB ++ LBL).
  Proof.
    intros L g LB LBL (ND & HIN & INJ). split; [exact ND |]. split; [| exact INJ].
    intros b Hb. destruct (HIN b Hb) as (k & Hk & Hin). exists k.
    split; [exact Hk | apply in_or_app; right; exact Hin].
  Qed.

   
  Lemma gzwi_cellsA : forall m L p g, repA m L p g ->
    rw_cells psegsAS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ gz_blkA m p /\ gz_ranges g /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
  Proof.
    intros m L p g Hrep. unfold GzStateA.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    unfold gz_cells in CL.
    assert (CM : rw_cells psegsAS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 4 cs) (skipn 4 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 24) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] _)) in C1.
      exact (proj1 C1). }
    assert (CS : rw_cells psegsAS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 7 cs) (skipn 7 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 40) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))] _)) in C1.
      exact (proj1 C1). }
    exact (conj CM (conj CS (conj BK (conj RG MD)))).
  Qed.

   
  Theorem gz_write_len0_specA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = 0 ->
      whandleA m d LBL p g ->
      call_preA GZWD GzWriteSA.GZWRITE_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzWriteSA.gz_write_zA RESV g buf src 0 d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gz_write) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf src lo B Ha0 Ha1 Ha2 HW Hpre.
    destruct HW as (HM & Hrep & HH & HWI & HIH).
    pose proof (gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (gzwi_cellsA m _ p g Hrep) as (_ & CSZ & BK & RG & _).
    pose proof (gzwi_handle_posA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p g Hpre Hrep HIH2) as P0.
    assert (SZR : 0 <= gz_size g < 2 ^ 31).
    { unfold gz_ranges in RG. destruct RG as (_ & _ & _ & _ & RS4 & _). unfold gz_u32 in RS4.
      pose proof (proj1 (proj1 HWI)) as WOK. unfold GzWrite_m.gz_wok in WOK.
      destruct WOK as (_ & W2 & W3 & _ & _ & _ & _ & _ & _ & WS).
      destruct (Z.eq_dec (gz_size g) 0) as [E | E]; [lia |].
      assert (EW : gz_size g = gz_want g) by first [ exact (proj1 (WS E)) | exact (proj1 (proj1 WS E)) ].
      lia. }
    pose proof HDW as HK. unfold GzWriteDSA.GZWRITE_FRAME_A in HK.
    destruct (GzAvailIdlePfA.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSA.GZWRITE_TICKS_A 160 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfA.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfA.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    unfold GzWriteSA.gz_write_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { exact (GzipWrite.Results.empty g src buf (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)). }
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a2 0 Ha2) as E2. subst a2.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    eapply ExecF.evtF_mono.
    all: try exact (GzWriteIdleWalkA.gz_write_len0_walkA RNG p buf (gz_size g) spz lo m F fc
                      ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      MI ST G1 G2 G3 G4 RIMG RSTK P0 CSZ SZR SB BK FB APART).
    intros ms' (m' & -> & MU & WM & MI' & ST').
    assert (CHG : chg lo spz m m').
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    pose proof CHG as CHG2. rewrite Espz in CHG2. rewrite Espz in ST'.
    unfold GzWriteSA.gz_w_postA. cbv beta iota.
    exists t0, t1, t2, (Z_to_bv 64 buf), (Z_to_bv 64 0), a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity |].
    split.
    { exact (GzRdOpsNrPfA.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5
               GZWD GzWriteSA.GZWRITE_TICKS_A AL RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) tp fc lo B _
               Hpre CHG2 MI' ST'). }
    split. { unfold GzCallA.gz_bkeepA. intros x e Hx. left. exact Hx. }
    split. { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk). }
    destruct (GzRdOpsNrPfA.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & HWI').
    unfold GzWriteSA.gz_whandleA.
    exact (conj HM (conj Hrep' (conj HH (conj (HWI' HWI) HIH)))).
  Qed.

   
  Theorem gzwrite_notw_specA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p ->
      ahandleA m d LBL p g -> gz_mode g <> GZ_WRITE ->
      call_preA GZFD GzWriteSA.GZWRITEF_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzWriteSA.gzwrite_zA RESV g buf src len d) st
        (w_postA GZFD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzwrite) fc None m (seg_rom psegsAS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf len src lo B Ha0 P0 HAH NW Hpre.
    destruct HAH as ((Hrep & HRD & HWR) & HIH).
    pose proof (gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (gzwi_cellsA m _ p g Hrep) as (CMD & _ & BK & _ & MD).
    assert (MR : gz_mode g = GZ_READ) by (destruct MD as [E | E]; [exact E | contradiction]).
    assert (MDR : 0 <= gz_mode g < 2 ^ 31) by (rewrite MR; unfold GZ_READ; lia).
    assert (NE : gz_mode g <> GzWriteFPfA.GZF_WRITE_MODE)
      by (unfold GzWriteFPfA.GZF_WRITE_MODE; unfold GZ_WRITE in NW; exact NW).
    pose proof HDF as HK. unfold GzWriteDSA.GZWRITEF_FRAME_A in HK.
    destruct (GzAvailIdlePfA.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFD GzWriteSA.GZWRITEF_TICKS_A 32 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfA.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfA.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    unfold GzWriteSA.gzwrite_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { unfold GzWrite_m.gzwrite_m. cbv beta.
      replace (gz_mode g =? GZ_WRITE) with false by (symmetry; apply Z.eqb_neq; exact NW).
      reflexivity. }
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfA.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    eapply ExecF.evtF_mono.
    all: try exact (GzWriteIdleWalkA.gzwrite_notw_walkA RNG p (gz_mode g) spz lo m F fc
                      ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD MDR SB BK FB APART NE).
    intros ms' (b13 & b15 & m' & -> & MU & WM & MI' & ST').
    assert (CHG : chg lo spz m m').
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    pose proof CHG as CHG2. rewrite Espz in CHG2. rewrite Espz in ST'.
    unfold GzWriteSA.gz_w_postA. cbv beta iota.
    exists t0, t1, t2, a1, a2, b13, (Z_to_bv 64 SHB), b15, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity |].
    split.
    { exact (GzRdOpsNrPfA.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5
               GZFD GzWriteSA.GZWRITEF_TICKS_A AL RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) tp fc lo B _
               Hpre CHG2 MI' ST'). }
    split. { unfold GzCallA.gz_bkeepA. intros x e Hx. left. exact Hx. }
    split. { unfold GzCallA.gz_lkeepA. intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk). }
    destruct (GzRdOpsNrPfA.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & _).
    unfold GzWriteSA.gz_ahandleA, GzStateA.gz_handle_invA.
    split; [| exact HIH].
    split; [exact Hrep' |]. split.
    - intros E. exact (RHF m m' _ p g lo spz (HRD E) HA CHG).
    - intros E. contradiction.
  Qed.
End GzWriteIdleA.
