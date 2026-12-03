(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedWriteA.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzWriteRun GzRunS GzRunFacts GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroModelL GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzWriteSA GzStateRebuildA ZliftSKitA ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzZeroPfA GzZeroPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzZeroWalkNA GzZeroRepSA GzZeroRep2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

 
Local Lemma gzlA_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms ->
  ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
  eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
Qed.

 
Lemma gzlA_ra512 : 0 <= GZZ_512 < 2 ^ 64 /\ GZZ_512 mod 2 = 0.
Proof. unfold GZZ_512. vm_compute. repeat split; congruence. Qed.

 
Local Lemma gzlA_bytes_firstn : forall (mm : mem) A bs n,
  bytes_at psegsAS mm A bs -> bytes_at psegsAS mm A (firstn n bs).
Proof.
  intros mm A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _].
  exact H.
Qed.

 
Local Lemma gzlA_s64_k : forall g k, gz_ranges g -> 0 <= k <= gz_skip g -> SysState.s64 (gz_pos g + k) = gz_pos g + k.
Proof.
  intros g k Hr Hk. apply GzZeroModelL.s64_id.
  unfold gz_ranges, gz_posbound, gz_u32, gz_s64, GZ_OFF_MAX in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  lia.
Qed.

Section PinnedZeroLoopA.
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
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation CDEPTH :=
    (GzWriteSA.GZCOMP_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation lpinA := (GzipRuntimePinA.pin psegsAS LOCPS).
  #[local] Abbreviation whA := (GzWriteSA.gz_whandleA gz_defrep gz_infrep).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

   
  Variables (Tc A0 : Z).
  Hypothesis HCOMP : PinnedWriteA.gz_comp_stmtA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
                       STRERR_DEPTH_A ERRNO_DEPTH_A Tc.
  Hypothesis HA0 : A0 + Tc < 2 ^ 31.
  Hypothesis HA0p : 0 <= A0.
  Hypothesis HTc : 0 <= Tc.
  Hypothesis HTc1 : 1 <= Tc.
   
  Hypothesis FDH : GzStateA.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateA.GZA_INFREP_HEAP_FRAME gz_infrep.

   
  Variables (gp tp : word) (spe p : Z) (L : alayout) (LB : list ablk3) (FK : list ablock) (lo B : Z).
  Variables (j : list byte) (w8 w16 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Hypothesis Hp : 0 < p.
  Hypothesis HSPH : spe <= 2 ^ 47.
  Hypothesis HSPL : HIGHMEM_LO <= spe - 144.
  Hypothesis HSEP : p + 248 <= spe - 144 \/ spe <= p.
  #[local] Abbreviation FRAME :=
    (gzz_frameL j w8 w16 (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).

   
  Variable Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop.
  Variable INVX : mem -> PStateA -> DSA -> list ablk3 -> bv 32 -> footprint -> gzst -> Prop.
  Hypothesis HX_mi : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g -> mem_inv psegsAS m.
  Hypothesis HX_walk : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (spe - 144) 144 /\ gz_fpA RNG p /\ gz_blkA m p.
  Hypothesis HX_fr : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g -> rw_cells psegsAS m (spe - 144) FRAME.
  Hypothesis HX_ids : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Hypothesis HX_blks : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g -> whA m d LBL p g ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d)).
  Hypothesis HX_bnd : forall m st d LBL fc RNG g, INVX m st d LBL fc RNG g ->
    (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k LBL ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Hypothesis HX_store : forall m m' st d LBL fc RNG g g', INVX m st d LBL fc RNG g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAS m m' -> mem_inv psegsAS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVX m' st d LBL fc RNG g'.
  Hypothesis HX_pre : forall m st d LBL fc RNG g ra', INVX m st d LBL fc RNG g -> DState.d_alloc_n d + Tc < 2 ^ 31 ->
    bv_unsigned ra' mod 2 = 0 ->
    call_preA CDEPTH Tc L RNG m st d LB LBL FK ra' (wz (spe - 144)) tp fc lo B /\ lpinA m tp.
  Hypothesis HX_post : forall m st d LBL fc RNG m' st' d' LBL' fc' RNG' gc g2,
    INVX m st d LBL fc RNG gc -> whA m d LBL p gc ->
    call_postA CDEPTH (wz (spe - 144)) tp L RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m' LBL' fc'
      B RNG' ->
    GzCallA.gz_bkeepA d d' LBL (GzStateBlkA.gzfpA (Lof d LBL) p gc) -> GzCallA.gz_lkeepA d d' LBL LBL' ->
    GzZeroLiftF.gz_oldkeepF d d' ->
    whA m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' < 2 ^ 31 ->
    INVX m' st' d' LBL' fc' RNG' g2.
  Hypothesis KEXIT : forall (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA) (LBLF : list ablk3) (fcF : bv 32)
      (RNGF : footprint) (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F' : bvmap 5 word),
    INVX mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAS RNGF (Q ((r, gF), dF) stF RNGF)
      (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F' GZZ_676 fcF mF).

  

  Local Lemma gzlA_app2 : forall (m : mem) A cs1 cs2, rw_cells psegsAS m A cs1 ->
    rw_cells psegsAS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsAS m A (cs1 ++ cs2).
  Proof.
    intros m A cs1 cs2 [[W1 B1] R1] [[W2 B2] R2]. split; [split|].
    - apply cells_wf_app. split; assumption.
    - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact W1. exact B2.
    - rewrite cells_size_app. destruct R1 as (A0' & A1 & H1). destruct R2 as (C0 & C1 & H2).
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (Z_lt_ge_dec i (Z.of_nat (cells_size cs1))) as [Lt|Ge]; [apply H1; lia|].
      replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply H2. lia.
  Qed.

  

  Local Lemma gzlA_keep2 : forall (m m' : mem) (Lm : N -> option ablk3) g (LBs : list ablk3) l1 h1 l2 h2,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(l1, h1); (l2, h2)] m m' ->
    p <= l1 -> h1 <= p + 152 -> p <= l2 -> h2 <= p + 152 ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    GzStateRebuildA.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm g LBs l1 h1 l2 h2 MU HL1 HH1 HL2 HH2 HIH HB Hap RV HP0 HPB.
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
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. apply MU. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hp'|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia.
    - intros a [Hp'|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

   
  Lemma gzlA_zloop : forall (f : nat) (g : gzst) (m : mem) (st : PStateA) (d : DSA) (LBL : list ablk3) (fc : bv 32)
      (RNG : footprint) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    (Z.to_nat (gz_skip g) < f)%nat ->
    INVX m st d LBL fc RNG g -> whA m d LBL p g ->
    8 <= gz_size g < 2 ^ 31 -> 0 < gz_skip g < 2 ^ 63 -> gz_avail_in g = 0 ->
    (exists b s k, gz_in g = Some (b, s) /\ Lof d LBL b = Some k
                   /\ (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k)
                   /\ Z.of_nat (length (GzStateP.zbytes (firstn (Z.to_nat (gz_size g)) s))) <= LibBlkMapA.ab3_size k
                   /\ bytes_at psegsAS m (LibBlkMapA.ab3_addr k) (GzStateP.zbytes (firstn (Z.to_nat (gz_size g)) s))) ->
    DState.d_alloc_n d = A0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    ImplA.implMDA RNG
      (liftA (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f false g) d) st Q
      (gzz_ms ra' spe gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) s5
         (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6))
         (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_428 fc m).
  Proof.
    induction f as [|f IH]; intros g m st d LBL fc RNG ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 F
      Hf INV HW Hsz Hsk Hav ZB Ean SW; [lia|].
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
    destruct (HX_walk _ _ _ _ _ _ _ INV) as (RIMG & RSTK & FPA & BLK).
    pose proof (HX_mi _ _ _ _ _ _ _ INV) as MI.
    pose proof (HX_fr _ _ _ _ _ _ _ INV) as FR.
     
    assert (CSZ : rw_cells psegsAS m (p + 40) [C4 (wz (gz_size g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 7 1 Hc).
    assert (CSK : rw_cells psegsAS m (p + 112) [C8 (wz (gz_skip g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 22 1 Hc).
    assert (CAV : rw_cells psegsAS m (p + 144) [C4 (wz (gz_avail_in g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 27 1 Hc).
    assert (CNI : rw_cells psegsAS m (p + 136)
                    [C8 (wz (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 26 1 Hc).
    assert (CIN : rw_cells psegsAS m (p + 48) [C8 (wz ia)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAS m p _ 9 1 Hc).
    set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
    assert (Hn : 0 < n < 2 ^ 31 /\ n <= gz_size g /\ n <= gz_skip g)
      by (unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
     
    apply gzlA_prefix.
    eapply (GzZeroWalkNA.gzz_p428nA RNG _ p (gz_size g) (gz_skip g) ia spe m F fc j w8 w16 (wz (p + 136))
              (wz (gz_avail_in g)) _ x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 (wz (p + 16)) (wz (shadow_of p + 2)) t3 t4 t5 t6
              RIMG RSTK MI HSPH HSPL Hp BLK FPA HSEP FR CSZ ltac:(lia) CSK ltac:(lia) CAV CNI CIN).
    intros n' m1 En MU1 WM1 MI1 BLK1 FR1 CSZ1 CSK1 CAV1 CNI1 CIN1.
    assert (En' : n' = n) by (rewrite En; unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
    clear En. subst n'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
     
    set (gc := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)).
    destruct ZB as (b & s & k & Ein & Ek & HAP & HLEN & HZ).
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & _ & Hbuf & _).
    assert (Bf : GzStateP.gz_bufs g = true)
      by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    assert (Hlive : gz_in_live g = (0, 0))
      by (unfold gz_in_live; destruct (gz_next_in g); [rewrite Hav; reflexivity | reflexivity]).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein, Hlive in Hbi. destruct Hbi as ((k' & Ek' & Eka & _) & _).
    rewrite Ek in Ek'. injection Ek' as <-.
    assert (HZn : bytes_at psegsAS m ia (GzStateP.zbytes (firstn (Z.to_nat n) s))).
    { rewrite <- Eka.
      assert (EZ : GzStateP.zbytes (firstn (Z.to_nat n) s)
                   = firstn (Z.to_nat n) (GzStateP.zbytes (firstn (Z.to_nat (gz_size g)) s))).
      { unfold GzStateP.zbytes. rewrite firstn_map, firstn_firstn. rewrite Nat.min_l by lia. reflexivity. }
      rewrite EZ. exact (gzlA_bytes_firstn m _ _ _ HZ). }
    destruct (HX_bnd _ _ _ _ _ _ _ INV) as ((HP0 & HPB) & HB).
    pose proof BLK as (AL & SZ & RV).
    assert (KEEP1 : GzStateRebuildA.gz_stw_keepA (Lof d LBL) p g m m1)
      by exact (gzlA_keep2 m m1 (Lof d LBL) g LBL (p + 144) (p + 148) (p + 136) (p + 144) MU1
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HIH HB Hap RV HP0 HPB).
     
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p cs 0 26 Hc) as PRE0.
    change (Z.of_nat (cells_size (firstn 0 cs))) with 0 in PRE0. rewrite Z.add_0_r in PRE0.
    change (firstn 26 (skipn 0 cs)) with (firstn 26 cs) in PRE0.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAS m p cs 28 4 Hc) as SUF0.
    change (Z.of_nat (cells_size (firstn 28 cs))) with 148 in SUF0.
    change (firstn 4 (skipn 28 cs)) with (skipn 28 cs) in SUF0.
    assert (Hc1 : rw_cells psegsAS m1 p
                    (GzStateP.gz_cells gc pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { change (GzStateP.gz_cells gc pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
        (firstn 26 cs ++ GzStateP.c8 (if n =? 0 then ni else GzStateP.gz_ptr_val ia (GpBuf 0))
           :: GzStateP.c4 n :: skipn 28 cs).
      rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)). unfold GzStateP.gz_ptr_val. rewrite Z.add_0_r.
      apply GzWalkKitP.gzk_cells_join.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                 [(p + 144, p + 148); (p + 136, p + 144)] m m1 p _ PRE0 MU1 WM1).
        change (Z.of_nat (cells_size (firstn 26 cs))) with 136.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
      - change (Z.of_nat (cells_size (firstn 26 cs))) with 136. exact CNI1.
      - change (Z.of_nat (cells_size (firstn 26 cs))) with 136.
        change (Z.of_nat (csize (GzStateP.c8 ia))) with 8.
        apply (gzlA_app2 m1 (p + 136 + 8) [GzStateP.c4 n] (skipn 28 cs)).
        + replace (p + 136 + 8) with (p + 144) by lia. exact CAV1.
        + change (Z.of_nat (cells_size [GzStateP.c4 n])) with 4.
          replace (p + 136 + 8 + 4) with (p + 148) by lia.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                   [(p + 144, p + 148); (p + 136, p + 144)] m m1 (p + 148) _ SUF0 MU1 WM1).
          change (Z.of_nat (cells_size (skipn 28 cs))) with 100.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
    assert (HW1 : whA m1 d LBL p gc)
      by exact (GzZeroRep2SA.zwhA_pass gz_defrep gz_infrep FDH FIH m m1 d LBL p g b s n pa ma ia oa nx st0 jk hw ef
                  rs fn ni no ao pad1 pad2 zr1 zr2 HW Hrest Hr Ein Hlive Bf ltac:(lia) ltac:(lia) ltac:(lia) HZn
                  HL1 HL2 HL3 HL4 WM1 KEEP1 Hc1).
    assert (OUT1 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m1 x = m x).
    { intros x Hx. apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
    pose proof (HX_store m m1 st d LBL fc RNG g gc INV WM1 MI1 OUT1 eq_refl eq_refl) as INV1.
    destruct gzlA_ra512 as (R512 & E512).
    assert (RA512 : bv_unsigned (wz GZZ_512) mod 2 = 0) by (rewrite unsigned_lit by exact R512; exact E512).
    destruct (HX_pre m1 st d LBL fc RNG gc (wz GZZ_512) INV1 ltac:(rewrite Ean; lia) RA512) as (PRE1 & PIN1).
    assert (HWc1 : GzWriteSA.gz_whandle_cA gz_defrep gz_infrep m1 d LBL p gc).
    { destruct HW1 as (E1 & E2 & E3 & E4 & E5).
      split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [| exact E5].
      exact (GzCallA.gz_whinv_c_ofA psegsAS _ _ _ _ E4). }
    pose proof (@ATOP_hi rc) as AHI.
     
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply (GzZeroLiftF.pass_seq5F _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG f false g d st Q _ _
              (proj1 Hwh) ltac:(lia) ltac:(lia) ltac:(lia) SW).
    - exact (proj1 (HX_blks _ _ _ _ _ _ _ INV1 HW1)).
    - exact (proj2 (HX_blks _ _ _ _ _ _ _ INV1 HW1)).
    - exact (proj1 (HX_ids _ _ _ _ _ _ _ INV1)).
    - exact (proj2 (HX_ids _ _ _ _ _ _ _ INV1)).
    - lia.
    - lia.
    - rewrite <- ZliftSKitA.implMDA_is_implMF.
      exact (HCOMP (wz GZZ_512) (wz (spe - 144)) gp tp t0 t1 t2 (wz (p + 40)) (wz p) (wz p) (wz 0) a2 a3 a4 a5 a6 a7
               (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2))
               (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6)) (wz (shadow_of p + 17))
               t3 t4 t5 t6 F fc m1 L RNG st d LB LBL FK p gc ZW_NO_FLUSH [] lo B
               ltac:(apply unsigned_lit; lia) eq_refl ltac:(cbv; split; discriminate) HWc1
               ltac:(intros a0' E0; discriminate E0) (fun _ => eq_refl) ltac:(intros E0; cbn in E0; lia)
               ltac:(intros a ptr; discriminate ptr) PIN1 PRE1).
    -  
      intros r g2 ext' es d1 st1 RNG1 ms1 Hcm EVO OKP Ent DRN Ean1 Esc1 Ecf1 SW1 HQ1.
      unfold GzWriteSA.gz_c_post_cA, GzWriteSA.gz_w_postA in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK & LK & HWc2 & BUFK & STR & AVL & NIN & IBK).
      subst ms1.
      pose proof (STR HW1) as HW2.
      destruct Hcm as (WW2 & PERM & (Eself & Es2 & Ew2 & Ein2 & Ek2 & Ed2 & Ea2 & Eni2 & Eerr2 & Epos2 & Ehv2) & RES).
      cbn [snd fst] in WW2, PERM, Eself, Es2, Ew2, Ein2, Ek2, Ed2, Ea2, Eni2, Eerr2, Epos2, Ehv2, RES.
      assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1)
        by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
      assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZeroModelL.kept_fresh es (DState.d_alloc_n d) (gz_blks gc) b0 ltac:(lia) ltac:(lia) EVO Hb0). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
      { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      assert (AB : DState.d_alloc_n d1 < 2 ^ 31).
      { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      pose proof (HX_post m1 st d LBL fc RNG m2 st1 d1 LBL2 fc' RNG1 gc g2 INV1 HW1 CP BK LK OKP HW2 Eself BREL Esc1 Ecf1 AM AB)
        as INV2.
       
      pose proof HW2 as (Hmd2 & Hrep2 & Hhv2 & Hwh2 & HIH2).
      pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3 & q4 &
                           HS2 & Hc2 & L1' & L2' & L3' & L4' & Hr2 & Hrest2 & Hb2 & Hm2 & Hap2 & Hblk2).
      destruct (HX_walk _ _ _ _ _ _ _ INV2) as (RIMG2 & RSTK2 & FPA2 & BLK2).
      pose proof (HX_mi _ _ _ _ _ _ _ INV2) as MI2.
      assert (CAV2 : rw_cells psegsAS m2 (p + 144) [C4 (wz (gz_avail_in g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 27 1 Hc2).
      assert (CPOS2 : rw_cells psegsAS m2 (p + 16) [C8 (wz (gz_pos g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 3 1 Hc2).
      assert (CSK2 : rw_cells psegsAS m2 (p + 112) [C8 (wz (gz_skip g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAS m2 p _ 22 1 Hc2).
      assert (Hr' : r = 0 \/ r = -1) by (destruct RES as [[E _]|[E _]]; [left|right]; exact E).
      assert (Eac : gz_avail_in gc = n) by reflexivity.
      assert (Ekc : gz_skip gc = gz_skip g) by reflexivity.
      destruct gzlA_ra512 as (R512' & E512').
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even GZZ_512 R512' E512').
      rewrite <- ZliftSKitA.implMDA_is_implMF.
      apply gzlA_prefix.
       
      eapply (GzZeroWalkNA.gzz_p512nA RNG1 _ p n (gz_avail_in g2) (gz_pos g2) (gz_skip g2) r spe m2 F' fc' (wz GZZ_512) gp tp
                u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 (wz (p + 48)) (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) u3 u4 u5 u6
                RIMG2 MI2 Hp BLK2 FPA2 CAV2 ltac:(rewrite Eac in Ea2; lia) ltac:(lia) CPOS2 CSK2
                ltac:(rewrite Ek2, Ekc; lia) Hr').
      intros m3 MU3 WM3 MI3 BLK3 CAV3 CPOS3 CSK3.
       
      set (k2 := n - gz_avail_in g2).
      assert (Hk : 0 <= k2 <= gz_skip g2) by (unfold k2; rewrite Eac in Ea2; rewrite Ek2, Ekc; lia).
      set (g3 := GzZeroModelL.zupd n g2).
      destruct (HX_bnd _ _ _ _ _ _ _ INV2) as ((HP0' & HPB') & HB2).
      pose proof BLK2 as (AL2 & SZ2 & RV2).
      assert (KEEP3 : GzStateRebuildA.gz_stw_keepA (Lof d1 LBL2) p g2 m2 m3)
        by exact (gzlA_keep2 m2 m3 (Lof d1 LBL2) g2 LBL2 (p + 16) (p + 24) (p + 112) (p + 120) MU3
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HIH2 HB2 Hap2 RV2 HP0' HPB').
      assert (OUT3 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m3 x = m2 x).
      { intros x Hx. apply MU3. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
      assert (N3 : forall a, p + 136 <= a < p + 144 -> m3 (wa a) = m2 (wa a)).
      { intros a Ha. apply MU3. rewrite wa_unsigned by lia.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
      set (cs2 := GzStateP.gz_cells g2 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4) in Hc2.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAS m2 p cs2 0 3 Hc2) as B0.
      change (Z.of_nat (cells_size (firstn 0 cs2))) with 0 in B0. rewrite Z.add_0_r in B0.
      change (firstn 3 (skipn 0 cs2)) with (firstn 3 cs2) in B0.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAS m2 p cs2 4 18 Hc2) as B1.
      change (Z.of_nat (cells_size (firstn 4 cs2))) with 24 in B1.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAS m2 p cs2 23 9 Hc2) as B2.
      change (Z.of_nat (cells_size (firstn 23 cs2))) with 120 in B2.
      change (firstn 9 (skipn 23 cs2)) with (skipn 23 cs2) in B2.
      assert (Hc3 : rw_cells psegsAS m3 p
                      (GzStateP.gz_cells g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4)).
      { change (GzStateP.gz_cells g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4) with
          (firstn 3 cs2 ++ GzStateP.c8 (SysState.s64 (gz_pos g2 + k2))
             :: (firstn 18 (skipn 4 cs2) ++ GzStateP.c8 (gz_skip g2 - k2) :: skipn 23 cs2)).
        rewrite (gzlA_s64_k g2 k2 Hr2 Hk).
        apply GzWalkKitP.gzk_cells_join.
        - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                   [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 p _ B0 MU3 WM3).
          change (Z.of_nat (cells_size (firstn 3 cs2))) with 16.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
        - change (Z.of_nat (cells_size (firstn 3 cs2))) with 16. exact CPOS3.
        - change (Z.of_nat (cells_size (firstn 3 cs2))) with 16.
          change (Z.of_nat (csize (GzStateP.c8 (gz_pos g2 + k2)))) with 8.
          replace (p + 16 + 8) with (p + 24) by lia.
          apply GzWalkKitP.gzk_cells_join.
          + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                     [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 (p + 24) _ B1 MU3 WM3).
            change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
          + change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            replace (p + 24 + 88) with (p + 112) by lia. exact CSK3.
          + change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            change (Z.of_nat (csize (GzStateP.c8 (gz_skip g2 - k2)))) with 8.
            replace (p + 24 + 88 + 8) with (p + 120) by lia.
            apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                     [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 (p + 120) _ B2 MU3 WM3).
            change (Z.of_nat (cells_size (skipn 23 cs2))) with 128.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
      assert (HW3 : whA m3 d1 LBL2 p g3)
        by exact (GzZeroRep2SA.zwhA_zupd gz_defrep gz_infrep FDH FIH m2 m3 d1 LBL2 p g2 n pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2
                    rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 HW2 Hrest2 Hr2 Hb2 Hk L1' L2' L3' L4' WM3 KEEP3 N3 Hc3).
      pose proof (HX_store m2 m3 st1 d1 LBL2 fc' RNG1 g2 g3 INV2 WM3 MI3 OUT3 eq_refl eq_refl) as INV3.
      assert (Es3 : gz_size g3 = gz_size g)
        by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2; reflexivity).
      assert (Ein3 : gz_in g3 = Some (b, s))
        by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_in]; rewrite Ein2; exact Ein).
      split; [| split].
      +  
        intros Hrm. subst r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms =>
          change (ImplA.implMDA RNG1
                    (liftA (fun _ : ZHooksS.gzhooks ZHooksS.zgS =>
                              ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) d1) st1 Q ms) end.
        apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 Q _)).
        rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
        pose proof HW3 as (Hmd3 & Hrep3 & Hhv3 & Hwh3 & HIH3).
        pose proof Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & z1 & z2 & z3 & z4 &
                             HS3 & Hc3' & M1 & M2 & M3 & M4 & Hr3 & Hrest3 & Hb3 & Hm3 & Hap3 & Hblk3).
        destruct (HX_walk _ _ _ _ _ _ _ INV3) as (RIMG3 & RSTK3 & FPA3 & _).
        pose proof (HX_fr _ _ _ _ _ _ _ INV3) as FR3.
        assert (CAV3' : rw_cells psegsAS m3 (p + 144) [C4 (wz (gz_avail_in g3))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAS m3 p _ 27 1 Hc3').
        assert (CNI3 : rw_cells psegsAS m3 (p + 136)
                         [C8 (wz (if gz_avail_in g3 =? 0 then ni3 else GzStateP.gz_ptr_val ia3 (gz_next_in g3)))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAS m3 p _ 26 1 Hc3').
        assert (CIN3 : rw_cells psegsAS m3 (p + 48) [C8 (wz ia3)])
          by exact (GzqRepCellsP.rw_cells_slice psegsAS m3 p _ 9 1 Hc3').
        eapply (GzZeroWalkNA.gzz_p632LnA RNG1 _ p ia3 spe m3 F' fc' j w8 w16 _ _ x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25
                  x26 x27 (wz GZZ_512) gp tp u0 u1 u2 _ _ _ _ ua4 ua5 ua6 ua7 _ _ _ _ _ u3 u4 u5 u6
                  RIMG3 RSTK3 MI3 HSPH HSPL Hp BLK3 FPA3 HSEP FR3 CAV3' CNI3 CIN3).
        intros m4 MU4 WM4 MI4 BLK4 FR4 CAV4 CNI4 CIN4.
        set (gF := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3)).
        assert (Bf3 : GzStateP.gz_bufs g3 = true)
          by (unfold GzStateP.gz_bufs; rewrite Es3, (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
        pose proof BLK3 as (AL3 & SZ3 & RV3).
        assert (KEEP4 : GzStateRebuildA.gz_stw_keepA (Lof d1 LBL2) p g3 m3 m4)
          by exact (gzlA_keep2 m3 m4 (Lof d1 LBL2) g3 LBL2 (p + 144) (p + 148) (p + 136) (p + 144) MU4
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HIH3 HB2 Hap3 RV3 HP0' HPB').
        set (cs3 := GzStateP.gz_cells g3 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ni3 no3 ao3 z1 z2 z3 z4) in Hc3'.
        pose proof (GzqRepCellsP.rw_cells_slice psegsAS m3 p cs3 0 26 Hc3') as D0.
        change (Z.of_nat (cells_size (firstn 0 cs3))) with 0 in D0. rewrite Z.add_0_r in D0.
        change (firstn 26 (skipn 0 cs3)) with (firstn 26 cs3) in D0.
        pose proof (GzqRepCellsP.rw_cells_slice psegsAS m3 p cs3 28 4 Hc3') as D1.
        change (Z.of_nat (cells_size (firstn 28 cs3))) with 148 in D1.
        change (firstn 4 (skipn 28 cs3)) with (skipn 28 cs3) in D1.
        assert (Hc4 : rw_cells psegsAS m4 p
                        (GzStateP.gz_cells gF pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ia3 no3 ao3 z1 z2 z3 z4)).
        { change (GzStateP.gz_cells gF pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ia3 no3 ao3 z1 z2 z3 z4) with
            (firstn 26 cs3 ++ GzStateP.c8 ia3 :: GzStateP.c4 0 :: skipn 28 cs3).
          apply GzWalkKitP.gzk_cells_join.
          - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                     [(p + 144, p + 148); (p + 136, p + 144)] m3 m4 p _ D0 MU4 WM4).
            change (Z.of_nat (cells_size (firstn 26 cs3))) with 136.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
          - change (Z.of_nat (cells_size (firstn 26 cs3))) with 136. exact CNI4.
          - change (Z.of_nat (cells_size (firstn 26 cs3))) with 136.
            change (Z.of_nat (csize (GzStateP.c8 ia3))) with 8.
            apply (gzlA_app2 m4 (p + 136 + 8) [GzStateP.c4 0] (skipn 28 cs3)).
            + replace (p + 136 + 8) with (p + 144) by lia. exact CAV4.
            + change (Z.of_nat (cells_size [GzStateP.c4 0])) with 4.
              replace (p + 136 + 8 + 4) with (p + 148) by lia.
              apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAS
                       [(p + 144, p + 148); (p + 136, p + 144)] m3 m4 (p + 148) _ D1 MU4 WM4).
              change (Z.of_nat (cells_size (skipn 28 cs3))) with 100.
              cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
        assert (HW4 : whA m4 d1 LBL2 p gF)
          by exact (GzZeroRep2SA.zwhA_fail gz_defrep gz_infrep FDH FIH m3 m4 d1 LBL2 p g3 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3
                      ef3 rs3 fn3 ni3 no3 ao3 z1 z2 z3 z4 b s HW3 Hrest3 Hr3 Hb3 ltac:(rewrite Es3; lia) Bf3 Ein3
                      M1 M2 M3 M4 WM4 KEEP4 Hc4).
        assert (OUT4 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m4 x = m3 x).
        { intros x Hx. apply MU4. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
        pose proof (HX_store m3 m4 st1 d1 LBL2 fc' RNG1 g3 gF INV3 WM4 MI4 OUT4 eq_refl eq_refl) as INV4.
        exact (KEXIT (-1) gF m4 st1 d1 LBL2 fc' RNG1 (wz GZZ_512) u0 u1 u2 (wz (p + 136)) (wz (gz_skip g2)) (wz (-1))
                 ua4 ua5 ua6 ua7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2))
                 (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6)) (wz (shadow_of p + 17))
                 u3 u4 u5 u6 F' INV4 HW4 (or_intror eq_refl)).
      +  
        intros Hr0 Hsk0. subst r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        unfold GzZeroModelL.zcont. cbv beta iota zeta.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with true by (symmetry; apply Z.eqb_eq; cbn [gz_set_skip gz_set_pos gz_skip]; fold n; lia) end.
        cbv iota.
        apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 Q _)).
        rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
        exact (KEXIT 0 g3 m3 st1 d1 LBL2 fc' RNG1 (wz GZZ_512) u0 u1 u2 (wz 0) (wz (gz_skip g2)) (wz (-1))
                 ua4 ua5 ua6 ua7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2))
                 (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6)) (wz (shadow_of p + 17))
                 u3 u4 u5 u6 F' INV3 HW3 (or_introl eq_refl)).
      +  
        intros Hr0 Hsk0. subst r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        assert (Hav2 : gz_avail_in g2 = 0) by exact (DRN eq_refl).
        unfold k2 in Hsk0. rewrite Ek2, Ekc, Hav2 in Hsk0.
        unfold GzZeroModelL.zcont. cbv beta iota zeta.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with false
            by (symmetry; apply Z.eqb_neq; cbn [gz_set_skip gz_set_pos gz_skip]; rewrite Ek2, Ekc, Hav2; fold n; lia) end.
        cbv iota.
        assert (Ek3 : gz_skip g3 = gz_skip g - n)
          by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_skip]; rewrite Ek2, Ekc, Hav2; lia).
        assert (Ent0 : GzRunS.gz_ntick es = 0%nat)
          by (unfold GzCompRunPf.ntz in Ent; cbn [fst Z.eqb] in Ent; lia).
         
        destruct BUFK as [BI _]. destruct (BI b s Ein) as (s1 & _ & EL).
        assert (Ek1 : Lof d1 LBL2 b = Some k) by (rewrite EL; exact Ek).
        assert (HZ0 : 0 <= LibBlkMapA.ab3_addr k) by (destruct HZ as (Z0 & _); exact Z0).
        assert (HZ3 : bytes_at psegsAS m3 (LibBlkMapA.ab3_addr k) (GzStateP.zbytes (firstn (Z.to_nat (gz_size g3)) s))).
        { rewrite Es3.
          apply (GzZeroRepSA.bytes_at_agreeZ m2 m3); [apply (GzZeroRepSA.bytes_at_agreeZ m1 m2);
                                                       [apply (GzZeroRepSA.bytes_at_agreeZ m m1 _ _ HZ)|]|].
          - intros a Ha. apply MU1. rewrite wa_unsigned by (destruct HZ as (_ & Z1 & _); lia).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia.
          - intros a Ha. apply (IBK b s k a Ein Ek). lia.
          - intros a Ha. apply MU3. rewrite wa_unsigned by (destruct HZ as (_ & Z1 & _); lia).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
        apply (IH g3 m3 st1 d1 LBL2 fc' RNG1 (wz GZZ_512) u0 u1 u2 (wz 0) (wz (n - gz_avail_in g2)) (wz (gz_skip g2))
                 (wz (-1)) ua4 ua5 ua6 ua7 (wz n) u3 u4 u5 u6 F').
        * rewrite Ek3. lia.
        * exact INV3.
        * exact HW3.
        * rewrite Es3. exact Hsz.
        * rewrite Ek3. lia.
        * unfold g3, GzZeroModelL.zupd. cbn [gz_set_skip gz_set_pos gz_avail_in]. exact Hav2.
        * exists b, s, k. split; [exact Ein3|]. split; [exact Ek1|]. split; [exact HAP|].
          split; [rewrite Es3; exact HLEN | exact HZ3].
        * rewrite Ean1. unfold GzRunFacts.gz_tick_end.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                     ltac:(lia) ltac:(lia)).
          rewrite Ent0. lia.
        * exact SW1.
  Qed.
End PinnedZeroLoopA.
