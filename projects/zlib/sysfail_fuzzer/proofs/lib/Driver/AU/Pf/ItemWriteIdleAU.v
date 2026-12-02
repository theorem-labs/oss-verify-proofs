(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzReadSAU ZliftSKitA GzWriteDSAU GzWriteSAU GzPutSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU GzRdOpsNrLeafPfAU WriterRepFrameAU GzAvailIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteLeafPfAU GzWriteFPfAU GzWriteIdlePfAU GzWriteIdlePf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFwriteIdleWalkAU.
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

Section GzPutIdleA.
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
  Variable STRLEN_DEPTH_A : Z.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Abbreviation w_postA :=
    (@GzWriteSAU.gz_w_postAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS).
  #[local] Abbreviation GZPSD :=
    (GzPutSAU.GZPUTS_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A STRLEN_DEPTH_A).
  #[local] Abbreviation GZFWD :=
    (GzPutSAU.GZFWRITE_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
       MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

  Hypothesis HDPS : GzWriteDSAU.GZPUTS_FRAME_AU <= GZPSD.
  Hypothesis HDFW : GzWriteDSAU.GZFWRITE_FRAME_AU <= GZFWD.
  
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
  
  Hypothesis RHF : forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (lo sp : Z),
    gz_rhinv m L p g -> ATOP <= lo -> chg lo sp m m' -> gz_rhinv m' L p g.

  Theorem gzfwrite_notw_specAU :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf size nitems : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3 = p -> 0 < p ->
      ahandleA m d LBL p g -> gz_mode g <> GZ_WRITE ->
      call_preA GZFWD GzPutSAU.GZFWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzPutSAU.gzfwrite_zAU RESV g buf src size nitems d) st
        (w_postA GZFWD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf size nitems src lo B Ha3 P0 HAH NW Hpre.
    destruct HAH as ((Hrep & HRD & HWR) & HIH).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (CMD & _ & BK & _ & MD).
    assert (MR : gz_mode g = GZ_READ) by (destruct MD as [E | E]; [exact E | contradiction]).
    assert (MDR : 0 <= gz_mode g < 2 ^ 31) by (rewrite MR; unfold GZ_READ; lia).
    assert (NE : gz_mode g <> GzWriteFPfAU.GZFU_WRITE_MODE)
      by (unfold GzWriteFPfAU.GZFU_WRITE_MODE; unfold GZ_WRITE in NW; exact NW).
    pose proof HDFW as HK. unfold GzWriteDSAU.GZFWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFWD GzPutSAU.GZFWRITE_TICKS_AU 48 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    unfold GzPutSAU.gzfwrite_zAU.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { unfold GzPut_m.gzfwrite_m, GzPut_m.gz_guard_w. cbv beta.
      replace (gz_mode g =? GZ_WRITE) with false by (symmetry; apply Z.eqb_neq; exact NW).
      reflexivity. }
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a3 p Ha3) as E0. subst a3.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    eapply ExecF.evtF_mono.
    all: try exact (GzFwriteIdleWalkAU.gzfwrite_notw_walkAU RNG p (gz_mode g) spz lo m F fc
                      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD MDR SB BK FB APART NE).
    intros ms' (r4 & r6 & m' & -> & MU & WM & MI' & ST').
    assert (CHG : chg lo spz m m').
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    pose proof CHG as CHG2. rewrite Espz in CHG2. rewrite Espz in ST'.
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists t0, t1, t2, a1, a2, (Z_to_bv 64 p), r4, (Z_to_bv 64 SHB), r6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity |].
    split.
    { exact (GzRdOpsNrPfAU.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5
               GZFWD GzPutSAU.GZFWRITE_TICKS_AU AL RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) tp fc lo B _
               Hpre CHG2 MI' ST'). }
    split. { unfold GzCallAU.gz_bkeepA. intros x e Hx. left. exact Hx. }
    split. { unfold GzCallAU.gz_lkeepA. intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk). }
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & _).
    unfold GzWriteSAU.gz_ahandleAU, GzLeafStateAU.gz_handle_invA.
    split; [| exact HIH].
    split; [exact Hrep' |]. split.
    - intros E. exact (RHF m m' _ p g lo spz (HRD E) HA CHG).
    - intros E. contradiction.
  Qed.

  Theorem gzfwrite_errw_specAU :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf size nitems : Z) (src : list Z) (lo B : Z),
      bv_unsigned a3 = p -> 0 < p ->
      ahandleA m d LBL p g -> gz_mode g = GZ_WRITE -> gz_err g <> Z_OK -> gz_again g = 0 ->
      call_preA GZFWD GzPutSAU.GZFWRITE_TICKS_AU AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzPutSAU.gzfwrite_zAU RESV g buf src size nitems d) st
        (w_postA GZFWD ahandleA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m AL RNG st d LB LBL FK p g buf size nitems src lo B Ha3 P0 HAH HM EN AG0 Hpre.
    destruct HAH as ((Hrep & HRD & HWR) & HIH).
    destruct (HWR HM) as (HH & HWI).
    pose proof (GzWriteIdlePfAU.gzwi_in_heap_app _ g LB LBL HIH) as HIH2.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gz_defrep gz_infrep m _ p g Hrep) as (CMD & _ & BK & RG & _).
    rewrite HM in CMD.
    assert (ERR : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { unfold gz_ranges in RG.
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RE & _).
      unfold gz_s32 in RE. exact RE. }
    pose proof (USpTac.sx32_small (gz_err g) ERR) as HE.
    pose proof HDFW as HK. unfold GzWriteDSAU.GZFWRITE_FRAME_AU in HK.
    destruct (GzAvailIdlePfAU.fr_entryA AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep L1 L3 L4 L6
                GZFWD GzPutSAU.GZFWRITE_TICKS_AU 48 AL RNG m st d LB LBL FK ra sp tp fc lo B p g
                ltac:(lia) Hpre Hrep HIH2)
      as (MI & ST & GEO & FP & APART & SB & FB & (HP0 & HPB) & HA & LD & HB).
    unfold GzRdOpsNrLeafPfAU.nrl_geoA in GEO. destruct GEO as (G1 & G2 & G3 & G4 & G5).
    unfold GzRdOpsNrLeafPfAU.nrl_fpA in FP. destruct FP as (RIMG & RSTK).
    unfold GzPutSAU.gzfwrite_zAU.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { unfold GzPut_m.gzfwrite_m. cbv beta.
      match goal with |- (if ?c then _ else _) _ = _ => replace c with true end; [reflexivity |].
      symmetry. unfold GzPut_m.gz_guard_w. rewrite HM, AG0, !Z.eqb_refl.
      replace (gz_err g =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact EN).
      reflexivity. }
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned a3 p Ha3) as E0. subst a3.
    pose proof (GzWriteLeafPfAU.gzw_word_of_unsigned sp _ eq_refl) as SPE.
    remember (bv_unsigned sp) as spz eqn:Espz in *.
    subst sp.
    assert (CELLS : forall m' : mem, Frame.munch [(spz - 48, spz)] m m' -> Frame.wmono psegsAUS m m' ->
              gz_blkA m' p /\ rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 (gz_err g))]
              /\ rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 (gz_again g))]).
    { intros m' MU WM.
      assert (CHG : chg lo spz m m').
      { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
      destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                  Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & _).
      destruct (GzWriteIdlePf2AU.gzwi_err_cellsA gz_defrep gz_infrep m' _ p g Hrep') as (CE & CA & BK').
      exact (conj BK' (conj CE CA)). }
    eapply ExecF.evtF_mono.
    all: try exact (GzFwriteIdleWalkAU.gzfwrite_errw_walkAU RNG p (gz_err g) (gz_again g) spz lo m F fc
                      (Z_to_bv 64 (gz_err g))
                      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                      MI ST G1 G2 G3 G4 RIMG RSTK P0 CMD SB BK FB APART CELLS HE ERR EN AG0).
    intros ms' (r4 & r5 & r6 & m' & -> & MU & WM & MI' & ST').
    assert (CHG : chg lo spz m m').
    { split; [exact WM |]. intros x Hx. apply MU. split; [lia | exact I]. }
    pose proof CHG as CHG2. rewrite Espz in CHG2. rewrite Espz in ST'.
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists t0, t1, t2, a1, a2, (Z_to_bv 64 p), r4, r5, r6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity |].
    split.
    { exact (GzRdOpsNrPfAU.nr_callpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
               errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS HPF L1 L2 L3 L5
               GZFWD GzPutSAU.GZFWRITE_TICKS_AU AL RNG m m' st d LB LBL FK ra (Z_to_bv 64 spz) tp fc lo B _
               Hpre CHG2 MI' ST'). }
    split. { unfold GzCallAU.gz_bkeepA. intros x e Hx. left. exact Hx. }
    split. { unfold GzCallAU.gz_lkeepA. intros x e k _ _ Hk. exact (LibBlkMapA.bmapA_In _ _ _ _ Hk). }
    destruct (WriterRepFrameAU.nr_reppostA gz_defrep gz_infrep FDH FIH m m' _ p g (LB ++ LBL) lo spz
                Hrep HIH2 HB HP0 HPB HA CHG) as (Hrep' & HWI').
    unfold GzWriteSAU.gz_ahandleAU, GzLeafStateAU.gz_handle_invA.
    split; [| exact HIH].
    split; [exact Hrep' |]. split.
    - intros E. exfalso. rewrite HM in E. unfold GZ_WRITE, GZ_READ in E. lia.
    - intros _. exact (conj HH (HWI' HWI)).
  Qed.
End GzPutIdleA.
