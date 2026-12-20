(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterRepFrameAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzReadSAU ZliftSKitA GzWriteDSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU GzRdOpsNrPfAU GzAvailIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteLeafPfAU GzWriteIdleWalkAU.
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
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).

Section GzWriteIdleAU.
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
  Variables (DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU : Z).
  Variables (MEMSET_DEPTH_AU MEMCPY_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation GZWD :=
    (GzWriteSAU.GZWRITE_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU
       MEMSET_DEPTH_AU MEMCPY_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU).
  #[local] Abbreviation GZFD :=
    (GzWriteSAU.GZWRITEF_DEPTH_AU DEFL_DEPTH_AU TMALLOC_DEPTH_AU FREE_DEPTH_AU TSWRITE_DEPTH_AU GZERROR_DEPTH_AU
       MEMSET_DEPTH_AU MEMCPY_DEPTH_AU STRERR_DEPTH_AU ERRNO_DEPTH_AU).

  Hypothesis HDW : GzWriteDSAU.GZWRITE_FRAME_AU <= GZWD.
  Hypothesis HDF : GzWriteDSAU.GZWRITEF_FRAME_AU <= GZFD.
  
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  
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
    unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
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
    rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]
    /\ rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
    /\ gz_blkA m p /\ gz_ranges g /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE).
  Proof.
    intros m L p g Hrep. unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    unfold gz_cells in CL.
    assert (CM : rw_cells psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 4 cs) (skipn 4 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 24) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 24) [C4 (Z_to_bv 64 (gz_mode g))] _)) in C1.
      exact (proj1 C1). }
    assert (CS : rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]).
    { pose proof CL as C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 7 cs) (skipn 7 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize c4 c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 40) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))] _)) in C1.
      exact (proj1 C1). }
    exact (conj CM (conj CS (conj BK (conj RG MD)))).
  Qed.

  Theorem gz_write_len0_specAU :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = 0 ->
      whandleA m d LBL p g ->
      call_preA GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzWriteSAU.gz_write_zAU RESV g buf src 0 d) st
        (w_postA GZWD whandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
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
    pose proof HDW as HK. unfold GzWriteDSAU.GZWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZWD GzWriteSAU.GZWRITE_TICKS_AU 160 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    unfold GzWriteSAU.gz_write_zAU.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { exact (GzipWrite.Results.empty g src buf (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)). }
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a0 p Ha0) as E0. subst a0.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a1 buf Ha1) as E1. subst a1.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a2 0 Ha2) as E2. subst a2.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    eapply ExecF.evtF_mono.
    all: try exact (GzWriteIdleWalkAU.gz_write_len0_walkAU RNG p buf (gz_size g) spz lo m F fc
                      ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      MI ST G1 G2 G3 G4 RIMG RSTK P0 CSZ SZR SB BK FB APART).
    intros ms' (m' & -> & MU & WM & MI' & ST').
    assert (CHG : chg lo spz m m').
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    pose proof CHG as CHG2. rewrite Espz in CHG2. rewrite Espz in ST'.
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists t0, t1, t2, (Z_to_bv 64 buf), (Z_to_bv 64 0), a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity |].
    split.
    { exact (GzRdOpsNrPfAU.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5
               GZWD GzWriteSAU.GZWRITE_TICKS_AU AL RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) tp fc lo B _
               Hpre CHG2 MI' ST'). }
    split. { unfold GzCallAU.gz_bkeepA. intros x e Hx. left. exact Hx. }
    split. { unfold GzCallAU.gz_lkeepA. intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk). }
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & HWI').
    unfold GzWriteSAU.gz_whandleAU.
    exact (conj HM (conj Hrep' (conj HH (conj (HWI' HWI) HIH)))).
  Qed.

End GzWriteIdleAU.
