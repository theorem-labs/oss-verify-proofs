(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAtAU.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState InitMem.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA AMemsetW AsanMemset6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzWriteSAU GzLeafRebuildAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMemsetLawAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzZeroPfAU GzZeroPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzZeroWalkAU GzZeroRepSAU GzZeroRep2SAU PinnedZeroLoopAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).

 
Lemma gzfA_ra256 : 0 <= GZZ_264 < 2 ^ 64 /\ GZZ_264 mod 2 = 0.
Proof. unfold GZZ_264. vm_compute. repeat split; congruence. Qed.
Lemma gzfA_ra308 : 0 <= GZZ_324 < 2 ^ 64 /\ GZZ_324 mod 2 = 0.
Proof. unfold GZZ_324. vm_compute. repeat split; congruence. Qed.

 
Local Lemma gzfA_shadow_off : forall a n x, amem_rng a n -> 0 <= x < 2 ^ 47 -> ~ (a <= shadow_of x < a + n).
Proof.
  intros a n x Ha Hx Hs. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs. change (2 ^ 47) with 140737488355328 in *.
  destruct Ha as [Ha|Ha]; Z.div_mod_to_equations; lia.
Qed.

 
Local Lemma gzfA_munch_cons : forall (m m' : mem) (w : Z * Z) (W : list (Z * Z)),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch (w :: W) m m'.
Proof.
  intros m m' [l h] W H x Hx. apply H. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Hx. tauto.
Qed.

Section PinnedZeroFirstAU.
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
    (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation lpinA := (GzipRuntimePinAU.pin psegsAUS LOCPS).
  #[local] Abbreviation whA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).

   
  Variables (Tc A0 : Z).
  Hypothesis HCOMP : PinnedWriteAtAU.zcomp_atAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
                       errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep
                       aclientS (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
                       STRERR_DEPTH_A ERRNO_DEPTH_A) Tc.
  Hypothesis HA0 : A0 + Tc < 2 ^ 31.
  Hypothesis HA0p : 0 <= A0.
  Hypothesis HTc : 0 <= Tc.
  Hypothesis HTc1 : 1 <= Tc.
   
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
   
  Hypothesis HRTMS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzMemsetLawAU.GZA_RT_MEMSET rt_cellsS.

   
  Variables (gp tp : word) (spe p : Z) (L : alayout) (LB : list ablk3) (FK : list ablock) (lo B : Z).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Hypothesis Hp : 0 < p.
  Hypothesis HSPH : spe <= 2 ^ 47.
  Hypothesis HSPL : HIGHMEM_LO <= spe - 144.
  Hypothesis HSEP : p + 248 <= spe - 144 \/ spe <= p.
   
  #[local] Abbreviation TAIL :=
    [C8 (wz (shadow_of (p + 40))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18;
     C8 x9; C8 x8; C8 x1].

   
  Variable Q : (Z * gzst) * DSA -> PStateA -> footprint -> machine_state -> Prop.
  Variable INVF : list cell -> mem -> PStateA -> DSA -> list ablk3 -> bv 32 -> footprint -> gzst -> Prop.
  Hypothesis HF_mi : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g -> mem_inv psegsAUS m.
  Hypothesis HF_walk : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (spe - 144) 144 /\ gz_fpA RNG p /\ gz_blkA m p.
  Hypothesis HF_fr : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g ->
    rw_cells psegsAUS m (spe - 144) (hd ++ TAIL).
  Hypothesis HF_ids : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Hypothesis HF_blks : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g -> whA m d LBL p g ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d)).
  Hypothesis HF_bnd : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g ->
    (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k LBL ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Hypothesis HF_store : forall hd hd' m m' st d LBL fc RNG g g', INVF hd m st d LBL fc RNG g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (spe - 144 <= bv_unsigned x < spe) -> m' x = m x) ->
    rw_cells psegsAUS m' (spe - 144) (hd' ++ TAIL) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> cells_size hd' = 32%nat -> INVF hd' m' st d LBL fc RNG g'.
  Hypothesis HF_pre : forall hd m st d LBL fc RNG g ra', INVF hd m st d LBL fc RNG g ->
    DState.d_alloc_n d + Tc < 2 ^ 31 -> bv_unsigned ra' mod 2 = 0 ->
    call_preA CDEPTH Tc L RNG m st d LB LBL FK ra' (wz (spe - 144)) tp fc lo B /\ lpinA m tp.
  Hypothesis HF_post : forall hd m st d LBL fc RNG m' st' d' LBL' fc' RNG' gc g2,
    INVF hd m st d LBL fc RNG gc -> whA m d LBL p gc ->
    call_postA CDEPTH (wz (spe - 144)) tp L RNG LB LBL FK (GzStateBlkA.gzfpA (Lof d LBL) p gc) lo m st' d' m' LBL' fc'
      B RNG' ->
    GzCallAU.gz_bkeepA d d' LBL (GzStateBlkA.gzfpA (Lof d LBL) p gc) -> GzCallAU.gz_lkeepA d d' LBL LBL' ->
    GzZeroLiftF.gz_oldkeepF d d' ->
    whA m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' < 2 ^ 31 ->
    INVF hd m' st' d' LBL' fc' RNG' g2.
  Hypothesis KEXITF : forall (hd : list cell) (r : Z) (gF : gzst) (mF : mem) (stF : PStateA) (dF : DSA)
      (LBLF : list ablk3) (fcF : bv 32) (RNGF : footprint)
      (ra' t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    INVF hd mF stF dF LBLF fcF RNGF gF -> whA mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNGF (Q ((r, gF), dF) stF RNGF)
      (gzz_ms ra' spe gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F' GZZ_764 fcF mF).
   
  Hypothesis HF_ms : forall hd m st d LBL fc RNG g, INVF hd m st d LBL fc RNG g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m lo (spe - 144)
    /\ lo <= spe - 144 - 2224 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo /\ ATOP <= lo
    /\ rt_cellsS m /\ rng RNG lo (spe - 144 - lo).
  

  Hypothesis HF_win : forall hd m st d LBL fc RNG g b s k n, INVF hd m st d LBL fc RNG g -> whA m d LBL p g ->
    gz_in g = Some (b, s) -> Lof d LBL b = Some k -> 0 < n <= LibBlkMapA.ab3_size k ->
    shz psegsAUS m (LibBlkMapA.ab3_addr k) n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (LibBlkMapA.ab3_addr k) n
    /\ rng RNG (LibBlkMapA.ab3_addr k) n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (LibBlkMapA.ab3_addr k) n.
   
  Hypothesis HF_disj : forall hd m st d LBL fc RNG g b1 b2 k1 k2, INVF hd m st d LBL fc RNG g -> whA m d LBL p g ->
    In b1 (gz_blks g) -> In b2 (gz_blks g) -> Lof d LBL b1 = Some k1 -> Lof d LBL b2 = Some k2 -> b1 <> b2 ->
    forall a, LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
      ~ (LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2).
   
  Hypothesis HF_fill : forall hd m m' st d LBL fc RNG g b s s' k n, INVF hd m st d LBL fc RNG g -> whA m d LBL p g ->
    gz_in g = Some (b, s) -> Lof d LBL b = Some k -> length s' = length s ->
    0 < n <= LibBlkMapA.ab3_size k ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
      [(spe - 144 - 2224, spe - 144); (LibBlkMapA.ab3_addr k, LibBlkMapA.ab3_addr k + n)] m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m' lo (spe - 144) ->
    INVF hd m' st d LBL fc RNG (gz_set_in (Some (b, s')) g).

   
  Local Lemma gzfA_store_st : forall hd m m' st d LBL fc RNG g g',
    cells_size hd = 32%nat -> INVF hd m st d LBL fc RNG g ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVF hd m' st d LBL fc RNG g'.
  Proof.
    intros hd m m' st d LBL fc RNG g g' SZ I W M O E1 E2.
    apply (HF_store hd hd m m' st d LBL fc RNG g g' I W M); [| | exact E1 | exact E2 | exact SZ].
    - intros x Hx _. exact (O x Hx).
    - apply (GzStateP.rw_cells_agree psegsAUS m m' (spe - 144) _ (HF_fr _ _ _ _ _ _ _ _ I) W).
      intros a Ha. rewrite cells_size_app, SZ in Ha. cbn [cells_size csize] in Ha.
      apply O. rewrite wa_unsigned by (unfold HIGHMEM_LO in HSPL; lia). lia.
  Qed.

  

  Local Lemma gzfA_keep3 : forall (m m' : mem) (Lm : N -> option ablk3) g (LBs : list ablk3) fl fh l1 h1 l2 h2,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(fl, fh); (l1, h1); (l2, h2)] m m' ->
    ATOP <= fl ->
    p <= l1 -> h1 <= p + 152 -> p <= l2 -> h2 <= p + 152 ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm g LBs fl fh l1 h1 l2 h2 MU HFL HL1 HH1 HL2 HH2 HIH HB Hap RV HP0 HPB.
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

   
  Local Lemma gzfA_wh_frame : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (g : gzst),
    whA m d LBL p g ->
    (forall k, In k LBL ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= spe - 144 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(spe - 144, spe)] m m' ->
    whA m' d LBL p g.
  Proof.
    intros m m' d LBL g (Hmd & Hrep & Hhv & Hwh & HIH) HB P0 PB LO WM MU.
    assert (HX : forall x : word, ~ (spe - 144 <= bv_unsigned x < spe) -> m' x = m x).
    { intros x Hx. apply MU. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact Hx| exact I]. }
    split; [exact Hmd|]. split.
    { exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' (Lof d LBL) p g LBL (spe - 144) spe FDH FIH Hrep HIH HB LO
               WM HX). }
    split; [exact Hhv|]. split; [| exact HIH].
    destruct Hwh as [W C]. split; [exact W|].
    intros Hs. destruct (C Hs) as (b & s & k & Ein & Ek & Hc). exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
    apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ Hc WM).
    intros a Ha. cbn [cells_size csize GzStateP.c8] in Ha. apply HX. rewrite wa_unsigned by lia. lia.
  Qed.

  

  Local Lemma gzfA_set_in : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (g : gzst) (b : N) (s s' : list Z)
      (k : ablk3),
    whA m d LBL p g -> List.NoDup (gz_blks g) ->
    gz_in g = Some (b, s) -> gz_in_live g = (0, 0) -> GzStateP.gz_bufs g = true -> Lof d LBL b = Some k ->
    length s' = length s -> byte_list s' ->
    (forall b2 k2, In b2 (gz_blks g) -> Lof d LBL b2 = Some k2 -> b2 <> b ->
       forall a, LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 ->
         ~ (LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)) ->
    (forall k2, In k2 LBL ->
       0 <= LibBlkMapA.ab3_addr k2 /\ 0 <= LibBlkMapA.ab3_size k2
       /\ LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 <= ATOP) ->
    0 <= p -> p + 248 <= ATOP ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    (forall a, 0 <= a < ATOP ->
       ~ (LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) -> m' (wa a) = m (wa a)) ->
    (forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    (exists j, rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k) [CB (length s) j]) ->
    whA m' d LBL p (gz_set_in (Some (b, s')) g).
  Proof.
    intros m m' d LBL g b s s' k (Hmd & Hrep & Hhv & Hwh & HIH) ND Ein Hlive Bf Ek Hl Hbl HDJ HBL P0 PB WM BK SK
      (jn & HJ).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (Eblk : gz_blks (gz_set_in (Some (b, s')) g) = gz_blks g).
    { unfold gz_blks. cbn [gz_set_in gz_self gz_path_blk gz_in gz_out gz_msg gz_strm]. rewrite Ein. reflexivity. }
     
    assert (BL : forall b2 k2, In b2 (gz_blks g) -> Lof d LBL b2 = Some k2 ->
                 0 <= LibBlkMapA.ab3_addr k2 /\ 0 <= LibBlkMapA.ab3_size k2
                 /\ LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 <= ATOP).
    { intros b2 k2 Hb2 Hk2. exact (HBL k2 (GzLeafStateAU.gz_in_heapA_blk (Lof d LBL) g LBL b2 k2 HIH Hb2 Hk2)). }
     
    assert (NE : forall b0, In b0 (GzStateBlkA.gz_ownedA g) -> b0 <> b ->
                 forall k0 a, Lof d LBL b0 = Some k0 ->
                 LibBlkMapA.ab3_addr k0 <= a < LibBlkMapA.ab3_addr k0 + LibBlkMapA.ab3_size k0 ->
                 m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b0 Hb0 Hne k0 a Hk0 Ha.
      assert (Hb0' : In b0 (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb0).
      destruct (BL b0 k0 Hb0' Hk0) as (B0 & B1 & B2).
      split; [apply BK; [lia | exact (HDJ b0 k0 Hb0' Hk0 Hne a Ha)] | apply SK; lia]. }
     
    assert (NDs : gz_path_blk g <> b
                  /\ (forall b0 s0, gz_out g = Some (b0, s0) -> b0 <> b)
                  /\ (forall b0 s0, gz_msg g = GzMsg b0 s0 -> b0 <> b)
                  /\ (forall b0, In b0 (gz_strm_blks (gz_strm g)) -> b0 <> b)).
    { unfold gz_blks in ND. rewrite Ein in ND. cbn [app] in ND.
      apply NoDup_cons_iff in ND. destruct ND as [_ ND].
      apply NoDup_cons_iff in ND. destruct ND as [NP ND].
      apply NoDup_cons_iff in ND. destruct ND as [NB _].
      split; [intros E; apply NP; left; exact (eq_sym E)|].
      split; [intros b0 s0 Eo E; subst b0; apply NB; apply in_or_app; left; rewrite Eo; cbn; left; reflexivity|].
      split; [intros b0 s0 Em E; subst b0; apply NB; apply in_or_app; right; apply in_or_app; left; rewrite Em; cbn;
              left; reflexivity|].
      intros b0 Hb0 E; subst b0; apply NB; apply in_or_app; right; apply in_or_app; right; exact Hb0. }
    destruct NDs as (NP & NO & NM & NS).
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
    assert (Hib : In b (GzStateBlkA.gz_ownedA g)) by exact (GzStateP.in_owned_in g b s Ein).
    pose proof (Hap b k Hib Ek) as HAP.
    destruct (BL b k (or_intror Hib) Ek) as (K0 & K1 & K2).
     
    assert (SA : forall a, p <= a < p + 248 -> m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. split; [apply BK; lia| apply SK; lia]. }
    split; [exact Hmd|].
    split.
    { exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
      split; [exact Hs|].
      split.
      { apply (GzStateP.rw_cells_agree psegsAUS m m' p _ Hc WM). intros a Hr2.
        cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in Hr2. exact (proj1 (SA a ltac:(lia))). }
      do 4 (split; [assumption|]).
      split.
      { destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                        & R19 & R20 & R21 & (RBP & RBM & _ & RBO) & RPB).
        exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
                 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21
                 (conj (conj RBP (conj RBM (conj Hbl RBO))) RPB)
                 )))))))))) ))))))))))). }
      split.
      { destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
        destruct Hpb as (kp & Hkp & HAp & Hnp).
        destruct (BL (gz_path_blk g) kp (or_intror (GzStateP.in_owned_path g)) Hkp) as (Q0 & Q1 & Q2).
        split; [exists kp; split; [exact Hkp|]; split; [exact HAp| exact Hnp]|].
        split.
        { apply (GzStateP.rw_cells_agree psegsAUS m m' pa _ Hpc WM). intros a Hr2. cbn [cells_size csize] in Hr2.
          exact (proj1 (NE _ (GzStateP.in_owned_path g) NP kp a Hkp ltac:(lia))). }
        split.
        { pose proof (rw_cells_bound psegsAUS _ _ _ Hpc) as [PB0 _].
          apply (GzLeafStateAU.blk_shA_agree m m' pa _ PB0 Hpsh); [apply SK; lia|]. intros x Hx. apply SK. lia. }
        split.
        { unfold GzStateAU.msg_okA in *. cbn [gz_set_in gz_msg gz_err].
          destruct (gz_msg g) as [|bm sm] eqn:Em; [exact Hmsg|].
          destruct Hmsg as (He & (km & Hkm & HAm & Hnm) & Hc2 & Hsh2).
          destruct (BL bm km (or_intror (GzStateP.in_owned_msg g bm sm Em)) Hkm) as (M0 & M1 & M2).
          split; [exact He|].
          split; [exists km; split; [exact Hkm|]; split; [exact HAm| exact Hnm]|].
          split.
          - apply (GzStateP.rw_cells_agree psegsAUS m m' ma _ Hc2 WM). intros a Hr2. cbn [cells_size csize] in Hr2.
            exact (proj1 (NE bm (GzStateP.in_owned_msg g bm sm Em) (NM bm sm eq_refl) km a Hkm ltac:(lia))).
          - pose proof (rw_cells_bound psegsAUS _ _ _ Hc2) as [MB0 _].
            apply (GzLeafStateAU.blk_shA_agree m m' ma _ MB0 Hsh2); [apply SK; lia|]. intros x Hx. apply SK. lia. }
        split.
        { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
          - change (gz_in (gz_set_in (Some (b, s')) g)) with (Some (b, s')).
            change (gz_in_live (gz_set_in (Some (b, s')) g)) with (gz_in_live g). rewrite Hlive. cbn [fst snd].
            rewrite Ein, Hlive in Hi. cbn [fst snd] in Hi.
            destruct Hi as ((ki & Eki & Eia & Hni) & _ & _ & _ & (SZi & RVi)).
            rewrite Ek in Eki. injection Eki as <-.
            split; [exists k; split; [exact Ek|]; split; [exact Eia| rewrite Hl; exact Hni]|].
            split; [lia|]. split; [lia|].
            split.
            + exists [], jn. apply GzZeroRepSAU.rw_cells_cb3Z. apply GzZeroRepSAU.rw_cells_cb1Z in HJ.
              destruct HJ as (LJ & BJ & WJ). rewrite <- Eia.
              split; [split; [reflexivity| split; [reflexivity| rewrite LJ, Hl; lia]]|].
              split; [exact BJ|].
              apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' _ _ _ _ WJ); lia.
            + rewrite Hl. split; [| exact RVi].
              apply (GzLeafStateAU.shz_agreeA psegsAUS m m' ia _ ltac:(lia) SZi); [apply SK; lia|].
              intros x Hx. apply SK. lia.
          - apply (GzLeafStateAU.buf_okA_agree m m' (Lof d LBL) (Lof d LBL) _ _ _ _ Ho WM).
            + intros b0 s0 E. reflexivity.
            + intros b0 s0 k0 a E Hk0 Hr2. exact (NE b0 (GzStateP.in_owned_out g b0 s0 E) (NO b0 s0 E) k0 a Hk0 Hr2).
            + intros b0 s0 k0 E Hk0. apply SK.
              destruct (BL b0 k0 (or_intror (GzStateP.in_owned_out g b0 s0 E)) Hk0) as (O0 & O1 & O2). lia. }
        { unfold GzStateAU.gz_strm_okA in *. cbn [gz_set_in gz_strm].
          destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
          - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
            

            apply (FDH m m' (Lof d LBL) (Lof d LBL) (p + 136) z ds Hd);
              [intros; reflexivity| exact WM| | intros a Ha0; apply SK; lia |].
            + intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
              * unfold GzStateP.gz_zs_kept in Hz. apply SA. lia.
              * assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
                exact (NE b0 (GzStateP.in_owned_strm g b0 Ho) ltac:(first [exact (NS b0 Ho) | exact (NS b0 Hb0)])
                         k0 a Hk2 Hr2).
            + intros b0 k0 Hb0 Hk2. assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
              destruct (BL b0 k0 (or_intror (GzStateP.in_owned_strm g b0 Ho)) Hk2) as (O0 & O1 & O2). apply SK. lia.
          -  
            apply (FIH m m' (Lof d LBL) (Lof d LBL) (p + 136) z st0 Hst);
              [intros; reflexivity| exact WM| | intros a Ha0; apply SK; lia |].
            + intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
              * unfold GzStateP.gz_zs_kept in Hz. apply SA. lia.
              * assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
                exact (NE b0 (GzStateP.in_owned_strm g b0 Ho) ltac:(first [exact (NS b0 Ho) | exact (NS b0 Hb0)])
                         k0 a Hk2 Hr2).
            + intros b0 k0 Hb0 Hk2. assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
              destruct (BL b0 k0 (or_intror (GzStateP.in_owned_strm g b0 Ho)) Hk2) as (O0 & O1 & O2). apply SK. lia. } }
      split.
      { intros E. change (GzStateP.gz_bufs (gz_set_in (Some (b, s')) g)) with (GzStateP.gz_bufs g) in E.
        rewrite Bf in E. discriminate E. }
      split; [exact Hm|].
      split.
      { intros b0 k0 H0 Hk0. apply (Hap b0 k0); [| exact Hk0].
        change (GzStateBlkA.gz_ownedA (gz_set_in (Some (b, s')) g)) with (tl (gz_blks (gz_set_in (Some (b, s')) g))) in H0.
        rewrite Eblk in H0. exact H0. }
      destruct Hblk as (AL & SZ & RV). split; [exact AL|]. split; [| exact RV].
      apply (GzLeafStateAU.shz0_agreeA psegsAUS m m' p 248 P0 ltac:(lia) SZ). intros x Hx. apply SK. lia. }
    split; [exact Hhv|].
    split.
    { destruct Hwh as [[W0 WX] C]. split; [split|].
      - exact (GzZeroModelL.wok_set_in g b s s' W0 Ein Hl Hbl).
      - exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX).
      - intros Hs0. destruct (C Hs0) as (b1 & s1 & k1 & Ein1 & Ek1 & Hc1). rewrite Ein in Ein1. injection Ein1 as <- <-.
        exists b, s', k1. split; [reflexivity|]. split; [exact Ek1|].
        apply (GzStateP.rw_cells_agree psegsAUS m m' (p + 136) _ Hc1 WM). intros a Ha.
        cbn [cells_size csize GzStateP.c8] in Ha. exact (proj1 (SA a ltac:(lia))). }
    unfold GzStateBlkA.gz_in_heapA in *. rewrite Eblk. exact HIH.
  Qed.

   
  Local Lemma gzfA_to_loop : forall (jL : list byte) (w8 w16 : word) (f : nat) (g : gzst) (m : mem) (st : PStateA)
      (d : DSA) (LBL : list ablk3) (fc : bv 32) (RNG : footprint)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    (Z.to_nat (gz_skip g) < f)%nat ->
    INVF [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))] m st d LBL fc RNG g -> whA m d LBL p g ->
    8 <= gz_size g < 2 ^ 31 -> 0 < gz_skip g < 2 ^ 63 -> gz_avail_in g = 0 ->
    (exists b s k, gz_in g = Some (b, s) /\ Lof d LBL b = Some k
                   /\ (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= p \/ p + 248 <= LibBlkMapA.ab3_addr k)
                   /\ Z.of_nat (length (GzStateP.zbytes (firstn (Z.to_nat (gz_size g)) s))) <= LibBlkMapA.ab3_size k
                   /\ bytes_at psegsAUS m (LibBlkMapA.ab3_addr k) (GzStateP.zbytes (firstn (Z.to_nat (gz_size g)) s))) ->
    DState.d_alloc_n d = A0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    ImplA.implMDA RNG
      (liftA (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f false g) d) st Q
      (gzz_ms ra' spe gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz (shadow_of p + 2))
         (wz (p + 16)) s5 (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) (wz (shadow_of p + 14))
         (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_476 fc m).
  Proof.
    intros jL w8 w16 f g m st d LBL fc RNG ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 t3 t4 t5 t6 F
      Hf INV HW Hsz Hsk Hav ZB Ean SW.
    assert (XS : forall m0 m0' st0 d0 LBL0 fc0 RNG0 g0 g0',
               INVF [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))] m0 st0 d0 LBL0 fc0 RNG0 g0 ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m0 m0' -> mem_inv psegsAUS m0' ->
               (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m0' x = m0 x) ->
               gz_self g0' = gz_self g0 -> gz_blks g0' = gz_blks g0 ->
               INVF [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))] m0' st0 d0 LBL0 fc0 RNG0 g0').
    { intros m0 m0' st0 d0 LBL0 fc0 RNG0 g0 g0' I0 W0 M0 O0 E1 E2.
      exact (gzfA_store_st [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))] m0 m0' st0 d0 LBL0 fc0 RNG0 g0 g0'
               ltac:(reflexivity) I0 W0 M0 O0 E1 E2). }
    eapply PinnedZeroLoopAU.gzlA_zloop with (INVX := INVF [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
      (j := jL) (w8 := w8) (w16 := w16) (HCOMP := HCOMP) (Q := Q) (L := L) (LB := LB) (FK := FK) (lo := lo) (B := B)
      (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18) (x19 := x19) (x20 := x20) (x21 := x21) (x22 := x22) (x23 := x23)
      (x24 := x24) (x25 := x25) (x26 := x26) (x27 := x27).
    all: first [ eassumption | exact XS | exact (HF_mi [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_walk [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_fr [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_ids [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_blks [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_bnd [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_pre [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (HF_post [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact (KEXITF [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))])
               | exact FDH | exact FIH | exact HA0 | exact HA0p | exact HTc | exact HTc1 | exact Hp | exact HSPH | exact HSPL
               | exact HSEP ].
  Qed.

   
  Lemma gzfA_zfirst : forall (g : gzst) (m : mem) (st : PStateA) (d : DSA) (LBL : list ablk3) (fc : bv 32)
      (RNG : footprint) (j0 : list byte)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVF [CB 32 j0] m st d LBL fc RNG g -> whA m d LBL p g ->
    8 <= gz_size g < 2 ^ 31 -> 0 < gz_skip g < 2 ^ 63 -> gz_avail_in g = 0 ->
    DState.d_alloc_n d = A0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    ImplA.implMDA RNG
      (liftA (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g))) true g) d)
      st Q
      (gzz_ms ra' spe gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 (wz SHB) s6 s5
         (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_176 fc m).
  Proof.
    intros g m st d LBL fc RNG j0 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 F
      INV HW Hsz Hsk Hav Ean SW.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & HL1 & HL2 & HL3 & HL4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
    destruct (HF_walk _ _ _ _ _ _ _ _ INV) as (RIMG & RSTK & FPA & BLK).
    pose proof (HF_mi _ _ _ _ _ _ _ _ INV) as MI.
    pose proof (HF_fr _ _ _ _ _ _ _ _ INV) as FR.
    destruct (HF_ms _ _ _ _ _ _ _ _ INV) as (STK & LO1 & LO2 & LO3 & RTC & RLO).
    destruct (HF_bnd _ _ _ _ _ _ _ _ INV) as ((HP0 & HPB) & HB).
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (HFR : p + 248 <= spe - 144) by lia.
     
    assert (CSZ : rw_cells psegsAUS m (p + 40) [C4 (wz (gz_size g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 7 1 Hc).
    assert (CSK : rw_cells psegsAUS m (p + 112) [C8 (wz (gz_skip g))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 22 1 Hc).
    assert (CIN : rw_cells psegsAUS m (p + 48) [C8 (wz ia)])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 9 1 Hc).
     
    destruct (proj2 Hwh ltac:(lia)) as (b & s & k & Ein & Ek & _).
    pose proof (proj1 (proj1 Hwh)) as W. unfold gz_wok in W.
    destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 ltac:(lia)) as (Esw & (b0 & bs0 & Ei0 & Hzl & Hbl) & _).
    rewrite Ein in Ei0. injection Ei0 as <- <-.
    unfold zlen in Hzl.
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & _ & Hbuf & _).
    assert (Bf : GzStateP.gz_bufs g = true)
      by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    assert (Hlive : gz_in_live g = (0, 0))
      by (unfold gz_in_live; destruct (gz_next_in g); [rewrite Hav; reflexivity | reflexivity]).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein, Hlive in Hbi. cbn [fst snd] in Hbi.
    pose proof Hbi as Hbi0.
    destruct Hbi as ((k' & Ek' & Eka & Hkn) & _ & _ & (j1 & j2 & Hcb) & (SZb & RVb)).
    rewrite Ek in Ek'. injection Ek' as <-.
    subst ia.
    assert (Ib : In b (gz_blks g))
      by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact (GzStateP.in_owned_in g b s Ein)).
    destruct (HB k (GzLeafStateAU.gz_in_heapA_blk (Lof d LBL) g LBL b k HIH Ib Ek)) as (K0 & K1 & K2).
    pose proof (Hap b k (GzStateP.in_owned_in g b s Ein) Ek) as HAP.
    set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
    assert (Hn : 0 < n < 2 ^ 31 /\ n <= gz_size g /\ n <= gz_skip g /\ (n = gz_skip g \/ n = gz_size g))
      by (unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
    assert (Hns : n <= Z.of_nat (length s)) by lia.
     
    destruct (HF_win _ _ _ _ _ _ _ _ _ _ _ n INV HW Ein Ek ltac:(lia)) as (SHZ & AWN & RNGD & WSR).
    destruct AWN as (AR8 & N40 & AWW).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win m (LibBlkMapA.ab3_addr k) n
                ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB in AR8; lia) AWW) as (WIN & WRS).
    destruct (HRTMS m RTC) as (RG1 & RG2 & RG3 & RG4 & RG5 & RG6).
    apply GzZeroRepSAU.rw_cells_cb3Z in Hcb. destruct Hcb as ((Lj1 & _ & Lj2) & Hbt & Hwr).
    assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite Lj1; reflexivity). subst j1.
    assert (Esl : gz_slice s 0 0 = []) by reflexivity. rewrite Esl in Hbt. cbn [GzStateP.zbytes map app] in Hbt.
    assert (DST : rw_cells psegsAUS m (LibBlkMapA.ab3_addr k) [CB (Z.to_nat n) (firstn (Z.to_nat n) j2)]).
    { apply GzZeroRepSAU.rw_cells_cb1Z. split; [rewrite firstn_length; lia|]. split.
      - exact (PinnedZeroLoopAU.gzlA_bytes_firstn m _ _ _ Hbt).
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m _ _ _ _ Hwr); lia. }
     
    apply PinnedZeroLoopAU.gzlA_prefix.
    eapply (GzZeroPfAU.gzz_p176AU RNG _ p (gz_size g) (gz_skip g) (LibBlkMapA.ab3_addr k) spe m F fc j0
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              ra' gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 s6 s5 (wz (shadow_of p + 18)) s9 s10 s11
              t3 t4 t5 t6 RIMG RSTK Hp BLK FPA FR CSZ ltac:(lia) CSK ltac:(lia) CIN).
    intros n' En.
    assert (En' : n' = n) by (rewrite En; unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
    clear En. subst n'.
     
    destruct gzfA_ra256 as (R256 & E256).
    assert (USP : bv_unsigned (wz (spe - 144)) = spe - 144) by (apply unsigned_lit; unfold HIGHMEM_LO in HSPL; lia).
    assert (UIA : bv_unsigned (wz (LibBlkMapA.ab3_addr k)) = LibBlkMapA.ab3_addr k) by (apply unsigned_lit; lia).
    assert (UN : bv_unsigned (wz n) = n) by (apply unsigned_lit; lia).
    assert (U0 : bv_unsigned (wz 0) = 0) by (apply unsigned_lit; lia).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut psegsAUS RNG
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset_post (wz GZZ_264) (wz (spe - 144)) gp tp
                 (wz p) (wz (p + 40)) (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz SHB) s6 (wz n)
                 (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) (wz (shadow_of p + 14)) s11 F fc
                 (wz (LibBlkMapA.ab3_addr k)) (wz 0) (wz n) lo m)).
    { unfold gzz_ms. change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset_spec RNG (wz GZZ_264) (wz (spe - 144)) gp tp
                t0 t1 t2 (wz p) (wz (p + 40)) (wz (LibBlkMapA.ab3_addr k)) (wz 0) (wz n) a3 a4 a5 a6 a7
                (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz SHB) s6 (wz n) (wz (shadow_of p + 18))
                (wz (shadow_of p + 6)) (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F fc m lo (firstn (Z.to_nat n) j2)
                (64 * (LibBlkMapA.ab3_addr k / 64)) (64 * ((LibBlkMapA.ab3_addr k + n + 63) / 64))).
      all: rewrite ?USP, ?UIA, ?UN.
      all: first [ exact MI | exact STK | exact LO2 | exact RG1 | exact RG2 | exact RG3 | exact RG4 | exact RG5
                 | exact RG6 | exact DST | exact WIN | exact WRS | exact RIMG | exact RLO | exact RNGD | exact WSR
                 | exact N40
                 | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_app_blk; [lia | exact AR8])
                 | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_unpoisoned_of_shz;
                    [lia | lia | lia | exact SHZ])
                 | (left; lia) | lia ]. }
    intros ms1 (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m' & Ems & MU & WM & MI' & STK'
                & HZc).
    subst ms1.
    rewrite USP, UIA, UN in MU. rewrite USP in STK'. rewrite UIA, UN, U0 in HZc.
    change (0 mod 256) with 0 in HZc.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even GZZ_264 R256 E256).
    assert (HZc' : rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])
      by exact HZc.
     
    assert (BK : forall a, 0 <= a < ATOP ->
                 ~ (LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k) -> m' (wa a) = m (wa a)).
    { intros a Ha Hk. apply MU. rewrite wa_unsigned by lia.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
    assert (BKin : forall a, LibBlkMapA.ab3_addr k + n <= a < LibBlkMapA.ab3_addr k + zlen s -> m' (wa a) = m (wa a)).
    { intros a Ha. unfold zlen in Ha. apply MU. rewrite wa_unsigned by lia.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
    assert (SK : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha.
      pose proof (gzfA_shadow_off (LibBlkMapA.ab3_addr k) (n + 8) a AR8 ltac:(lia)) as SO.
      assert (SB : 0 <= shadow_of a < spe - 144 - 2224).
      { clear - Ha ALO AHI LO1 LO3. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      apply MU. rewrite wa_unsigned by lia.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
     
    pose proof (GzZeroRepSAU.buf_okA_memset0Z m m' (Lof d LBL) b s (LibBlkMapA.ab3_addr k) n Hbi0
                  ltac:(unfold zlen; lia) WM BKin (fun a Ha => SK a ltac:(unfold zlen in Ha; lia)) HZc') as Hbm.
    destruct Hbm as (_ & _ & _ & (jA & jB & HcB) & _).
    apply GzZeroRepSAU.rw_cells_cb3Z in HcB. destruct HcB as ((LA & LB' & LC) & HbB & HwB).
    assert (Hlen1 : length (splice s 0 (repeat 0 (Z.to_nat n))) = length s)
      by (clear - Hns Hn; rewrite (GzZeroModelL.splice0_repeat s (Z.to_nat n)) by lia;
          rewrite app_length, repeat_length, skipn_length; lia).
    assert (HJ : exists j, rw_cells psegsAUS m' (LibBlkMapA.ab3_addr k) [CB (length s) j]).
    { exists (jA ++ GzStateP.zbytes (gz_slice (splice s 0 (repeat 0 (Z.to_nat n))) 0 n) ++ jB).
      apply GzZeroRepSAU.rw_cells_cb1Z.
      split; [rewrite !app_length; lia|]. split; [exact HbB|].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.wr_at_sub psegsAUS m' _ _ _ _ HwB); lia. }
    assert (Hbl1 : byte_list (splice s 0 (repeat 0 (Z.to_nat n)))) by exact (GzZeroModelL.byte_list_splice0 s _ Hbl).
    assert (EZ : GzStateP.zbytes (firstn (Z.to_nat n) (splice s 0 (repeat 0 (Z.to_nat n))))
                 = repeat (Z_to_bv 8 0) (Z.to_nat n)).
    { rewrite (GzZeroModelL.splice0_repeat s (Z.to_nat n)) by lia.
      rewrite firstn_app, repeat_length, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
      rewrite firstn_all2 by (rewrite repeat_length; lia).
      unfold GzStateP.zbytes. apply map_repeat. }
    assert (HZr : bytes_at psegsAUS m' (LibBlkMapA.ab3_addr k) (repeat (Z_to_bv 8 0) (Z.to_nat n))).
    { apply GzZeroRepSAU.rw_cells_cb1Z in HZc'. exact (proj1 (proj2 HZc')). }
    set (s1z := splice s 0 (repeat 0 (Z.to_nat n))) in *.
    set (g0 := gz_set_in (Some (b, s1z)) g).
     
    assert (HDJ : forall b2 k2, In b2 (gz_blks g) -> Lof d LBL b2 = Some k2 -> b2 <> b ->
                  forall a, LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 ->
                    ~ (LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k))
      by (intros b2 k2 Hb2 Hk2 Hne; exact (HF_disj _ _ _ _ _ _ _ _ b2 b k2 k INV HW Hb2 Ib Hk2 Ek Hne)).
    pose proof (gzfA_set_in m m' d LBL g b s s1z k HW (proj1 (HF_blks _ _ _ _ _ _ _ _ INV HW)) Ein Hlive Bf Ek Hlen1
                  Hbl1 HDJ HB HP0 HPB WM BK SK HJ) as HW0.
    fold g0 in HW0.
    pose proof (HF_fill _ m m' st d LBL fc RNG g b s s1z k n INV HW Ein Ek Hlen1 ltac:(lia) MU WM MI' STK') as INV0.
    fold g0 in INV0.
    pose proof HW0 as (Hmd0 & Hrep0 & Hhv0 & Hwh0 & HIH0).
    pose proof Hrep0 as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' &
                         pad1' & pad2' & zr1' & zr2' & HS' & Hc' & L1' & L2' & L3' & L4' & Hr' & Hrest' & Hb' & Hm'
                         & Hap' & Hblk').
    assert (Ein0 : gz_in g0 = Some (b, s1z)) by reflexivity.
    assert (Hlive0 : gz_in_live g0 = (0, 0)) by exact Hlive.
    assert (Bf0 : GzStateP.gz_bufs g0 = true) by exact Bf.
    assert (Es0 : gz_size g0 = gz_size g) by reflexivity.
    pose proof Hrest' as Hrest1. destruct Hrest1 as (_ & _ & _ & _ & Hbuf' & _).
    destruct (Hbuf' Bf0) as [Hbi' _]. rewrite Ein0, Hlive0 in Hbi'.
    destruct Hbi' as ((kq & Ekq & Eka2 & _) & _). rewrite Ek in Ekq. injection Ekq as <-.
    subst ia'.
    destruct (HF_walk _ _ _ _ _ _ _ _ INV0) as (RIMG0 & RSTK0 & FPA0 & BLK0).
    pose proof (HF_mi _ _ _ _ _ _ _ _ INV0) as MI0.
    pose proof (HF_fr _ _ _ _ _ _ _ _ INV0) as FR0.
    assert (CAV0 : rw_cells psegsAUS m' (p + 144) [C4 (wz (gz_avail_in g0))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 27 1 Hc').
    assert (CNI0 : rw_cells psegsAUS m' (p + 136)
                     [C8 (wz (if gz_avail_in g0 =? 0 then ni' else
                                GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in g0)))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 26 1 Hc').
    assert (CIN0 : rw_cells psegsAUS m' (p + 48) [C8 (wz (LibBlkMapA.ab3_addr k))])
      by exact (GzqRepCellsP.rw_cells_slice psegsAUS m' p _ 9 1 Hc').
     
    eapply (GzZeroWalkAU.gzz_p264nAU RNG _ p n (LibBlkMapA.ab3_addr k) spe m' F fc j0 (wz (gz_avail_in g0)) _
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              (wz GZZ_264) gp tp u0 u1 u2 (wz (LibBlkMapA.ab3_addr k)) ua1 ua2 ua3 ua4 ua5 ua6 ua7 (wz (p + 112)) s6
              (wz (shadow_of p + 14)) s11 u3 u4 u5 u6
              RIMG0 RSTK0 MI0 HSPH HSPL Hp BLK0 FPA0 HSEP FR0 CAV0 CNI0 CIN0 ltac:(lia)).
    intros m1 j' MU1 WM1 MI1 BLK1 FR1 CAV1 CNI1 CIN1.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    set (gc := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)).
    assert (KEEP1 : GzLeafRebuildAU.gz_stw_keepA (Lof d LBL) p g0 m' m1)
      by exact (gzfA_keep3 m' m1 (Lof d LBL) g0 LBL (spe - 144) spe (p + 144) (p + 148) (p + 136) (p + 144) MU1
                  ltac:(clear - LO1 LO3; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) HIH0 HB Hap' (proj2 (proj2 BLK0)) HP0 HPB).
     
    set (cs := GzStateP.gz_cells g0 pa' ma' (LibBlkMapA.ab3_addr k) oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1'
                 pad2' zr1' zr2') in Hc'.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m' p cs 0 26 Hc') as PRE0.
    change (Z.of_nat (cells_size (firstn 0 cs))) with 0 in PRE0. rewrite Z.add_0_r in PRE0.
    change (firstn 26 (skipn 0 cs)) with (firstn 26 cs) in PRE0.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m' p cs 28 4 Hc') as SUF0.
    change (Z.of_nat (cells_size (firstn 28 cs))) with 148 in SUF0.
    change (firstn 4 (skipn 28 cs)) with (skipn 28 cs) in SUF0.
    assert (Hc1 : rw_cells psegsAUS m1 p
                    (GzStateP.gz_cells gc pa' ma' (LibBlkMapA.ab3_addr k) oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao'
                       pad1' pad2' zr1' zr2')).
    { change (GzStateP.gz_cells gc pa' ma' (LibBlkMapA.ab3_addr k) oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1'
                pad2' zr1' zr2') with
        (firstn 26 cs ++ GzStateP.c8 (if n =? 0 then ni' else GzStateP.gz_ptr_val (LibBlkMapA.ab3_addr k) (GpBuf 0))
           :: GzStateP.c4 n :: skipn 28 cs).
      rewrite (proj2 (Z.eqb_neq n 0) ltac:(clear - Hn; lia)). unfold GzStateP.gz_ptr_val. rewrite Z.add_0_r.
      apply GzWalkKitP.gzk_cells_join.
      - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                 [(spe - 144, spe); (p + 144, p + 148); (p + 136, p + 144)] m' m1 p _ PRE0 MU1 WM1).
        change (Z.of_nat (cells_size (firstn 26 cs))) with 136.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
      - change (Z.of_nat (cells_size (firstn 26 cs))) with 136. exact CNI1.
      - change (Z.of_nat (cells_size (firstn 26 cs))) with 136.
        change (Z.of_nat (csize (GzStateP.c8 (LibBlkMapA.ab3_addr k)))) with 8.
        apply (PinnedZeroLoopAU.gzlA_app2 m1 (p + 136 + 8) [GzStateP.c4 n] (skipn 28 cs)).
        + replace (p + 136 + 8) with (p + 144) by lia. exact CAV1.
        + change (Z.of_nat (cells_size [GzStateP.c4 n])) with 4.
          replace (p + 136 + 8 + 4) with (p + 148) by lia.
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                   [(spe - 144, spe); (p + 144, p + 148); (p + 136, p + 144)] m' m1 (p + 148) _ SUF0 MU1 WM1).
          change (Z.of_nat (cells_size (skipn 28 cs))) with 100.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
    assert (HZn : bytes_at psegsAUS m' (LibBlkMapA.ab3_addr k) (GzStateP.zbytes (firstn (Z.to_nat n) s1z)))
      by (rewrite EZ; exact HZr).
    assert (HW1 : whA m1 d LBL p gc)
      by exact (GzZeroRep2SAU.zwhA_pass gz_defrep gz_infrep FDH FIH m' m1 d LBL p g0 b s1z n pa' ma' (LibBlkMapA.ab3_addr k)
                  oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2' HW0 Hrest' Hr' Ein0 Hlive0 Bf0
                  ltac:(rewrite Es0; clear - Hsz; lia) ltac:(clear - Hn; lia) ltac:(rewrite Es0; clear - Hn; lia) HZn L1' L2' L3' L4' WM1 KEEP1 Hc1).
    assert (OUT1 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (spe - 144 <= bv_unsigned x < spe) -> m1 x = m' x).
    { intros x Hx Hy. clear - Hx Hy MU1. apply MU1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
    pose proof (HF_store _ [CB 24 j'; C8 (wz (p + 136))] m' m1 st d LBL fc RNG g0 gc INV0 WM1 MI1 OUT1 FR1 eq_refl eq_refl
                  ltac:(reflexivity)) as INV1.
    destruct gzfA_ra308 as (R308 & E308).
    assert (RA308 : bv_unsigned (wz GZZ_324) mod 2 = 0) by (rewrite unsigned_lit by exact R308; exact E308).
    destruct (HF_pre _ m1 st d LBL fc RNG gc (wz GZZ_324) INV1 ltac:(rewrite Ean; lia) RA308) as (PRE1 & PIN1).

    assert (Egc : GzZeroModelL.zpass_in true g = gc).
    { unfold GzZeroModelL.zpass_in. rewrite Ein. reflexivity. }
     
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply (GzZeroLiftF.pass_seq5F _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG (Z.to_nat (gz_skip g)) true g d st Q _ _
              (proj1 Hwh) ltac:(clear - Hsz; lia) ltac:(clear - Hsz; lia) ltac:(clear - Hsk; lia) SW).
    - rewrite Egc. exact (proj1 (HF_blks _ _ _ _ _ _ _ _ INV1 HW1)).
    - rewrite Egc. exact (proj2 (HF_blks _ _ _ _ _ _ _ _ INV1 HW1)).
    - exact (proj1 (HF_ids _ _ _ _ _ _ _ _ INV1)).
    - exact (proj2 (HF_ids _ _ _ _ _ _ _ _ INV1)).
    - lia.
    - lia.
    - rewrite Egc. rewrite <- ZliftSKitA.implMDA_is_implMF.
      exact (HCOMP (wz GZZ_324) (wz (spe - 144)) gp tp u0 u1 u2 (wz p) (wz (p + 40)) (wz p) (wz 0) ua2 ua3 ua4 ua5 ua6 ua7
               (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) (wz SHB) s6 (wz n) (wz (shadow_of p + 18))
               (wz (shadow_of p + 6)) (wz (shadow_of p + 14)) (wz (shadow_of p + 17))
               u3 u4 u5 u6 F fc m1 L RNG st d LB LBL FK p gc ZW_NO_FLUSH [] lo B
               ltac:(apply unsigned_lit; lia) eq_refl ltac:(cbv; split; discriminate) HW1
               ltac:(intros a0' E0; discriminate E0) (fun _ => eq_refl) ltac:(intros E0; cbn in E0; lia)
               ltac:(intros a ptr; discriminate ptr) PIN1 PRE1).
    -  
      intros r g2 ext' es d1 st1 RNG1 ms1 Hcm EVO OKP Ent DRN Ean1 Esc1 Ecf1 SW1 HQ1.
      rewrite Egc in Hcm, EVO.
      unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (v0 & v1 & v2 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK2 & LK & HWc2 & BUFK & STR & AVL & NIN & IBK).
      subst ms1.
      pose proof (STR HW1) as HW2.
      destruct Hcm as (WW2 & PERM & (Eself & Es2 & Ew2 & Ein2 & Ekk2 & Ed2 & Ea2 & Eni2 & Eerr2 & Epos2 & Ehv2) & RES).
      cbn [snd fst] in WW2, PERM, Eself, Es2, Ew2, Ein2, Ekk2, Ed2, Ea2, Eni2, Eerr2, Epos2, Ehv2, RES.
      assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1)
        by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
      assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZeroModelL.kept_fresh es (DState.d_alloc_n d) (gz_blks gc) b0 ltac:(clear - HA0p HA0 Ean Hnt HTc1; lia) ltac:(clear - HA0p HA0 Ean Hnt HTc1; lia) EVO Hb0). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
      { clear - Ean1 HA0p HA0 Ean Hnt HTc1. rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      assert (AB : DState.d_alloc_n d1 < 2 ^ 31).
      { clear - Ean1 HA0p HA0 Ean Hnt HTc1. rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      pose proof (HF_post _ m1 st d LBL fc RNG m2 st1 d1 LBL2 fc' RNG1 gc g2 INV1 HW1 CP BK2 LK OKP HW2 Eself BREL Esc1 Ecf1
                    AM AB) as INV2.
       
      pose proof HW2 as (Hmd2 & Hrep2 & Hhv2 & Hwh2 & HIH2).
      pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & q1 & q2 & q3 &
                           q4 & HS2 & Hc2 & M1' & M2' & M3' & M4' & Hr2 & Hrest2 & Hb2 & Hm2 & Hap2 & Hblk2).
      destruct (HF_walk _ _ _ _ _ _ _ _ INV2) as (RIMG2 & RSTK2 & FPA2 & BLK2).
      pose proof (HF_mi _ _ _ _ _ _ _ _ INV2) as MI2.
      assert (CAV2 : rw_cells psegsAUS m2 (p + 144) [C4 (wz (gz_avail_in g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 27 1 Hc2).
      assert (CPOS2 : rw_cells psegsAUS m2 (p + 16) [C8 (wz (gz_pos g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 3 1 Hc2).
      assert (CSK2 : rw_cells psegsAUS m2 (p + 112) [C8 (wz (gz_skip g2))])
        by exact (GzqRepCellsP.rw_cells_slice psegsAUS m2 p _ 22 1 Hc2).
      assert (Hrr : r = 0 \/ r = -1) by (destruct RES as [[E _]|[E _]]; [left|right]; exact E).
      assert (Eac : gz_avail_in gc = n) by reflexivity.
      assert (Ekc : gz_skip gc = gz_skip g) by reflexivity.
      assert (Esc : gz_size gc = gz_size g) by reflexivity.
      destruct gzfA_ra308 as (R308' & E308').
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even GZZ_324 R308' E308').
      rewrite <- ZliftSKitA.implMDA_is_implMF.
      apply PinnedZeroLoopAU.gzlA_prefix.
       
      assert (pos_range : 0 <= gz_pos g2 /\ gz_pos g2 + n < 2^63).
      { assert (pos_bound : gz_posbound g2) by (clear - Hr2; unfold gz_ranges in Hr2; tauto).
        unfold gz_posbound, GZ_OFF_MAX in pos_bound. rewrite Hhv2 in pos_bound.
        rewrite <- Ekc, <- Ekk2 in Hn. clear - pos_bound Hn. lia. }
      eapply (GzZeroWalkAU.gzz_p324nAU RNG1 _ p n (gz_avail_in g2) (gz_pos g2) (gz_skip g2) r spe m2 F' fc' (wz GZZ_324) gp tp
                v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 (wz (p + 48)) s6 (wz (shadow_of p + 6)) (wz (shadow_of p + 17))
                v3 v4 v5 v6
                RIMG2 MI2 Hp BLK2 FPA2 CAV2 ltac:(rewrite Eac in Ea2; clear - Ea2 Hn; lia) ltac:(clear - Hn; lia) CPOS2 (proj1 pos_range) (proj2 pos_range) CSK2
                ltac:(rewrite Ekk2, Ekc; clear - Hsk; lia) ltac:(rewrite Ekk2, Ekc; clear - Hn; lia) Hrr).
      intros m3 MU3 WM3 MI3 BLK3 CAV3 CPOS3 CSK3.
       
      set (k2 := n - gz_avail_in g2).
      assert (Hk : 0 <= k2 <= gz_skip g2) by (unfold k2; rewrite Eac in Ea2; rewrite Ekk2, Ekc; clear - Ea2 Hn; lia).
      set (g3 := GzZeroModelL.zupd n g2).
      destruct (HF_bnd _ _ _ _ _ _ _ _ INV2) as ((HP0' & HPB') & HB2).
      pose proof BLK2 as (AL2 & SZ2 & RV2).
      assert (KEEP3 : GzLeafRebuildAU.gz_stw_keepA (Lof d1 LBL2) p g2 m2 m3)
        by exact (gzfA_keep3 m2 m3 (Lof d1 LBL2) g2 LBL2 spe spe (p + 16) (p + 24) (p + 112) (p + 120)
                    (gzfA_munch_cons m2 m3 (spe, spe) _ MU3)
                    ltac:(clear - LO1 LO3; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) HIH2 HB2 Hap2 RV2 HP0' HPB').
      assert (OUT3 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m3 x = m2 x).
      { intros x Hx. apply MU3. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; clear - Hx; lia. }
      assert (N3 : forall a, p + 136 <= a < p + 144 -> m3 (wa a) = m2 (wa a)).
      { intros a Ha. apply MU3. rewrite wa_unsigned by lia.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; lia. }
      set (cs2 := GzStateP.gz_cells g2 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4) in Hc2.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m2 p cs2 0 3 Hc2) as B0.
      change (Z.of_nat (cells_size (firstn 0 cs2))) with 0 in B0. rewrite Z.add_0_r in B0.
      change (firstn 3 (skipn 0 cs2)) with (firstn 3 cs2) in B0.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m2 p cs2 4 18 Hc2) as B1.
      change (Z.of_nat (cells_size (firstn 4 cs2))) with 24 in B1.
      pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m2 p cs2 23 9 Hc2) as B2.
      change (Z.of_nat (cells_size (firstn 23 cs2))) with 120 in B2.
      change (firstn 9 (skipn 23 cs2)) with (skipn 23 cs2) in B2.
      assert (Hc3 : rw_cells psegsAUS m3 p
                      (GzStateP.gz_cells g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4)).
      { change (GzStateP.gz_cells g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4) with
          (firstn 3 cs2 ++ GzStateP.c8 (SysState.s64 (gz_pos g2 + k2))
             :: (firstn 18 (skipn 4 cs2) ++ GzStateP.c8 (gz_skip g2 - k2) :: skipn 23 cs2)).
        rewrite (PinnedZeroLoopAU.gzlA_s64_k g2 k2 Hr2 Hk).
        apply GzWalkKitP.gzk_cells_join.
        - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                   [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 p _ B0 MU3 WM3).
          change (Z.of_nat (cells_size (firstn 3 cs2))) with 16.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
        - change (Z.of_nat (cells_size (firstn 3 cs2))) with 16. exact CPOS3.
        - change (Z.of_nat (cells_size (firstn 3 cs2))) with 16.
          change (Z.of_nat (csize (GzStateP.c8 (gz_pos g2 + k2)))) with 8.
          replace (p + 16 + 8) with (p + 24) by lia.
          apply GzWalkKitP.gzk_cells_join.
          + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                     [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 (p + 24) _ B1 MU3 WM3).
            change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
          + change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            replace (p + 24 + 88) with (p + 112) by lia. exact CSK3.
          + change (Z.of_nat (cells_size (firstn 18 (skipn 4 cs2)))) with 88.
            change (Z.of_nat (csize (GzStateP.c8 (gz_skip g2 - k2)))) with 8.
            replace (p + 24 + 88 + 8) with (p + 120) by lia.
            apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                     [(p + 16, p + 24); (p + 112, p + 120)] m2 m3 (p + 120) _ B2 MU3 WM3).
            change (Z.of_nat (cells_size (skipn 23 cs2))) with 128.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
      assert (HW3 : whA m3 d1 LBL2 p g3)
        by exact (GzZeroRep2SAU.zwhA_zupd gz_defrep gz_infrep FDH FIH m2 m3 d1 LBL2 p g2 n pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2
                    rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 HW2 Hrest2 Hr2 Hb2 Hk M1' M2' M3' M4' WM3 KEEP3 N3 Hc3).
      pose proof (gzfA_store_st [CB 24 j'; C8 (wz (p + 136))] m2 m3 st1 d1 LBL2 fc' RNG1 g2 g3 eq_refl INV2 WM3 MI3 OUT3
                    eq_refl eq_refl) as INV3.
      assert (Es3 : gz_size g3 = gz_size g)
        by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2; reflexivity).
      assert (Ein3 : gz_in g3 = Some (b, s1z))
        by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_in]; rewrite Ein2; reflexivity).
      split; [| split].
      +  
        intros Hrm y13 y14. subst r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms =>
          change (ImplA.implMDA RNG1
                    (liftA (fun _ : ZHooksS.gzhooks ZHooksS.zgS =>
                              ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))) d1) st1 Q ms) end.
        apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 Q _)).
        rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
        pose proof HW3 as (Hmd3 & Hrep3 & Hhv3 & Hwh3 & HIH3).
        pose proof Hrep3 as (pa3 & ma3 & ia3 & oa3 & nx3 & st3 & jk3 & hw3 & ef3 & rs3 & fn3 & ni3 & no3 & ao3 & z1 & z2 & z3
                             & z4 & HS3 & Hc3' & N1 & N2 & N3' & N4 & Hr3 & Hrest3 & Hb3 & Hm3 & Hap3 & Hblk3).
        destruct (HF_walk _ _ _ _ _ _ _ _ INV3) as (RIMG3 & RSTK3 & FPA3 & _).
        pose proof (HF_fr _ _ _ _ _ _ _ _ INV3) as FR3.
        assert (CAV3' : rw_cells psegsAUS m3 (p + 144) [C4 (wz (gz_avail_in g3))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAUS m3 p _ 27 1 Hc3').
        assert (CNI3 : rw_cells psegsAUS m3 (p + 136)
                         [C8 (wz (if gz_avail_in g3 =? 0 then ni3 else GzStateP.gz_ptr_val ia3 (gz_next_in g3)))])
          by exact (GzqRepCellsP.rw_cells_slice psegsAUS m3 p _ 26 1 Hc3').
        assert (CIN3 : rw_cells psegsAUS m3 (p + 48) [C8 (wz ia3)])
          by exact (GzqRepCellsP.rw_cells_slice psegsAUS m3 p _ 9 1 Hc3').
        eapply (GzZeroWalkAU.gzz_p720nAU RNG1 _ p ia3 spe m3 F' fc' j' _ _ x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25
                  x26 x27 (wz GZZ_324) gp tp v0 v1 v2 _ _ _ _ _ _ _ _ _ _ _ _ _ v3 v4 v5 v6
                  RIMG3 RSTK3 MI3 HSPH HSPL Hp BLK3 FPA3 HSEP FR3 CAV3' CNI3 CIN3).
        intros m4 MU4 WM4 MI4 BLK4 FR4 CAV4 CNI4 CIN4.
        set (gF := gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3)).
        assert (Bf3 : GzStateP.gz_bufs g3 = true)
          by (unfold GzStateP.gz_bufs; rewrite Es3, (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
        pose proof BLK3 as (AL3 & SZ3 & RV3).
        assert (KEEP4 : GzLeafRebuildAU.gz_stw_keepA (Lof d1 LBL2) p g3 m3 m4)
          by exact (gzfA_keep3 m3 m4 (Lof d1 LBL2) g3 LBL2 spe spe (p + 144) (p + 148) (p + 136) (p + 144)
                      (gzfA_munch_cons m3 m4 (spe, spe) _ MU4)
                      ltac:(clear - LO1 LO3; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia) HIH3 HB2 Hap3 RV3 HP0' HPB').
        set (cs3 := GzStateP.gz_cells g3 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ni3 no3 ao3 z1 z2 z3 z4) in Hc3'.
        pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m3 p cs3 0 26 Hc3') as D0.
        change (Z.of_nat (cells_size (firstn 0 cs3))) with 0 in D0. rewrite Z.add_0_r in D0.
        change (firstn 26 (skipn 0 cs3)) with (firstn 26 cs3) in D0.
        pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m3 p cs3 28 4 Hc3') as D1.
        change (Z.of_nat (cells_size (firstn 28 cs3))) with 148 in D1.
        change (firstn 4 (skipn 28 cs3)) with (skipn 28 cs3) in D1.
        assert (Hc4 : rw_cells psegsAUS m4 p
                        (GzStateP.gz_cells gF pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ia3 no3 ao3 z1 z2 z3 z4)).
        { change (GzStateP.gz_cells gF pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3 ef3 rs3 fn3 ia3 no3 ao3 z1 z2 z3 z4) with
            (firstn 26 cs3 ++ GzStateP.c8 ia3 :: GzStateP.c4 0 :: skipn 28 cs3).
          apply GzWalkKitP.gzk_cells_join.
          - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                     [(p + 144, p + 148); (p + 136, p + 144)] m3 m4 p _ D0 MU4 WM4).
            change (Z.of_nat (cells_size (firstn 26 cs3))) with 136.
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia.
          - change (Z.of_nat (cells_size (firstn 26 cs3))) with 136. exact CNI4.
          - change (Z.of_nat (cells_size (firstn 26 cs3))) with 136.
            change (Z.of_nat (csize (GzStateP.c8 ia3))) with 8.
            apply (PinnedZeroLoopAU.gzlA_app2 m4 (p + 136 + 8) [GzStateP.c4 0] (skipn 28 cs3)).
            + replace (p + 136 + 8) with (p + 144) by lia. exact CAV4.
            + change (Z.of_nat (cells_size [GzStateP.c4 0])) with 4.
              replace (p + 136 + 8 + 4) with (p + 148) by lia.
              apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.rw_cells_transport psegsAUS
                       [(p + 144, p + 148); (p + 136, p + 144)] m3 m4 (p + 148) _ D1 MU4 WM4).
              change (Z.of_nat (cells_size (skipn 28 cs3))) with 100.
              cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from]. repeat split; try exact I; lia. }
        assert (HW4 : whA m4 d1 LBL2 p gF)
          by exact (GzZeroRep2SAU.zwhA_fail gz_defrep gz_infrep FDH FIH m3 m4 d1 LBL2 p g3 pa3 ma3 ia3 oa3 nx3 st3 jk3 hw3
                      ef3 rs3 fn3 ni3 no3 ao3 z1 z2 z3 z4 b s1z HW3 Hrest3 Hr3 Hb3 ltac:(rewrite Es3; lia) Bf3 Ein3
                      N1 N2 N3' N4 WM4 KEEP4 Hc4).
        assert (OUT4 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m4 x = m3 x).
        { intros x Hx. apply MU4. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; clear - Hx; lia. }
        pose proof (gzfA_store_st [CB 24 j'; C8 (wz (p + 136))] m3 m4 st1 d1 LBL2 fc' RNG1 g3 gF eq_refl INV3 WM4 MI4 OUT4
                      eq_refl eq_refl) as INV4.
        eapply (KEXITF _ (-1) gF m4 st1 d1 LBL2 fc' RNG1); [exact INV4 | exact HW4 | right; reflexivity].
      +  
        intros Hr0 Hsk0 y13 y14. subst r.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        unfold GzZeroModelL.zcont. cbv beta iota zeta.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with true by (symmetry; apply Z.eqb_eq; cbn [gz_set_skip gz_set_pos gz_skip]; fold n; clear - Hsk0; lia) end.
        cbv iota.
        apply (proj2 (ZliftSKitA.zliftS_retA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ d1 st1 Q _)).
        rewrite ZliftSKitA.implMDA_is_implMF. apply ZliftSKitF.implMF_retD.
        eapply (KEXITF _ 0 g3 m3 st1 d1 LBL2 fc' RNG1); [exact INV3 | exact HW3 | left; reflexivity].
      +  
        intros Hr0 Hsk0 y13 y14. subst r.
        assert (Hav2 : gz_avail_in g2 = 0) by exact (DRN eq_refl).
        unfold k2 in Hsk0. rewrite Ekk2, Ekc, Hav2 in Hsk0.
        assert (Ek3 : gz_skip g3 = gz_skip g - n)
          by (unfold g3, GzZeroModelL.zupd; cbn [gz_set_skip gz_set_pos gz_skip]; rewrite Ekk2, Ekc, Hav2; lia).
        assert (Ens : n = gz_size g) by (clear - Hn Hsk0; lia).
        assert (Ent0 : GzRunS.gz_ntick es = 0%nat)
          by (unfold GzCompRunPf.ntz in Ent; cbn [fst Z.eqb] in Ent; lia).
        pose proof (HF_fr _ _ _ _ _ _ _ _ INV3) as FR3.
        destruct (HF_walk _ _ _ _ _ _ _ _ INV3) as (RIMG3 & RSTK3 & _ & _).
        eapply (GzZeroPf2AU.gzz_p452AU RNG1 _ p spe (shadow_of (p + 40)) m3 F' fc' j' (wz (p + 136))
                  x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27); [exact RIMG3|exact RSTK3|exact MI3|exact FR3|].
        intros m4 jL w8 w16 MU4 WM4 MI4 FR4.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
        unfold GzZeroModelL.zcont. cbv beta iota zeta.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with false
            by (symmetry; apply Z.eqb_neq; cbn [gz_set_skip gz_set_pos gz_skip]; rewrite Ekk2, Ekc, Hav2; fold n; clear - Hsk0; lia) end.
        cbv iota.
        assert (OUT4 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> ~ (spe - 144 <= bv_unsigned x < spe) ->
                       m4 x = m3 x).
        { intros x Hx Hy. apply MU4. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [exact Hy| exact I]. }
        pose proof (HF_store _ [CB 8 jL; C8 w8; C8 w16; C8 (wz (p + 136))] m3 m4 st1 d1 LBL2 fc' RNG1 g3 g3 INV3 WM4 MI4
                      OUT4 FR4 eq_refl eq_refl ltac:(reflexivity)) as INV4.
        pose proof (gzfA_wh_frame m3 m4 d1 LBL2 g3 HW3 HB2 HP0' HPB' ltac:(lia) WM4 MU4) as HW4.
         
        destruct BUFK as [BI _]. destruct (BI b s1z Ein0) as (s1 & _ & EL).
        assert (Ek1 : Lof d1 LBL2 b = Some k) by (rewrite EL; exact Ek).
        assert (HZ4 : bytes_at psegsAUS m4 (LibBlkMapA.ab3_addr k) (repeat (Z_to_bv 8 0) (Z.to_nat n))).
        { apply (GzZeroRepSAU.bytes_at_agreeZ m3 m4); [apply (GzZeroRepSAU.bytes_at_agreeZ m2 m3);
            [apply (GzZeroRepSAU.bytes_at_agreeZ m1 m2); [apply (GzZeroRepSAU.bytes_at_agreeZ m' m1 _ _ HZr)|]|]|];
            rewrite repeat_length.
          - intros a Ha. apply MU1. rewrite wa_unsigned by (clear - Ha K0 K2 Hkn Hns AHI Hn; lia).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; clear - Ha K0 K2 Hkn Hns Hn HAP LO1 LO3; lia.
          - intros a Ha. apply (IBK b s1z k a Ein0 Ek). lia.
          - intros a Ha. apply MU3. rewrite wa_unsigned by (clear - Ha K0 K2 Hkn Hns AHI Hn; lia).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; clear - Ha K0 K2 Hkn Hns Hn HAP LO1 LO3; lia.
          - intros a Ha. apply MU4. rewrite wa_unsigned by (clear - Ha K0 K2 Hkn Hns AHI Hn; lia).
            cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. repeat split; try exact I; clear - Ha K0 K2 Hkn Hns Hn HAP LO1 LO3; lia. }
        apply (gzfA_to_loop jL w8 w16 (Z.to_nat (gz_skip g)) g3 m4 st1 d1 LBL2 fc' RNG1).
        * rewrite Ek3. clear - Hsk Hn Hsk0; lia.
        * exact INV4.
        * exact HW4.
        * rewrite Es3. exact Hsz.
        * rewrite Ek3. clear - Hsk Hn Hsk0; lia.
        * unfold g3, GzZeroModelL.zupd. cbn [gz_set_skip gz_set_pos gz_avail_in]. exact Hav2.
        * exists b, s1z, k. split; [exact Ein3|]. split; [exact Ek1|]. split; [exact HAP|].
          rewrite Es3, <- Ens, EZ. rewrite repeat_length. split; [lia| exact HZ4].
        * clear - Ean1 HA0p HA0 Ean Ent0 HTc1. rewrite Ean1. unfold GzRunFacts.gz_tick_end.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                     ltac:(lia) ltac:(lia)).
          rewrite Ent0. lia.
        * exact SW1.
  Qed.
End PinnedZeroFirstAU.
