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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzWriteRun LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA StackA ShadowWrA LayoutA StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AFake_iface Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a CalleeIF6a RtCellsA CalleeSnp6a.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
Local Notation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
Local Notation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.
Local Notation shadow_of := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of.
Local Notation stk_shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0.
Local Notation stk_shw := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.stk_shw.
Local Notation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
Local Notation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.
Local Notation nshz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz.
Local Notation shbase_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shbase_ok.
Local Notation shz := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz.
Local Notation in_block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_block.
Local Notation in_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake.
Local Notation lb_remove := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ.
Local Notation zapart := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart.
Local Notation amem_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.amem_rng.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng.
 
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Definition to_ablockS (b : ablk3) : ablock :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b).

 
Definition GZA_PAGE : Z := 4096.

Section GzCallA.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variables (img_lo img_hi : Z).
  Variable SYS_B : Z.
   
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

   
  Definition gz_blocksA (LB LBL : list ablk3) (FK : list ablock) : list ablock :=
    map to_ablockS (LB ++ LBL) ++ FK.

  

  Definition gz_fp0A (L : alayout) (RNG : footprint) (lo : Z) : Prop :=
    rng RNG lo (al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo)
    /\ rng RNG img_lo (img_hi - img_lo)
    /\ rng RNG (shadow_of img_lo) (shadow_of img_hi - shadow_of img_lo).

   
  Definition gz_dpreA (D : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (sp tp : word) (lo B : Z) : Prop :=
    AHEAPS L RNG (psa_m st) (gz_blocksA LB LBL FK) m
    /\ LibBlkMapA.lbl_relA (DState.d_blocks d) LBL /\ List.NoDup (map fst (DState.d_blocks d))
    /\ rauxv_okA m B /\ bv_unsigned sp <= B
    /\ sys_preA D m (DslZlibS.zt_sys (DState.d_t d)) sp tp lo
    /\ errno_preA D m sp tp (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
    /\ sched_rep m d
    /\ ATOP + GZA_PAGE <= lo
     
    /\ mem_inv psegsS m
    /\ rt_cellsS m /\ glob_shzS m
    /\ stk_shz0 psegsS m (bv_unsigned sp) D /\ stk_shw psegsS m (bv_unsigned sp) D
    /\ gz_fp0A L RNG lo
     
    /\ rng RNG (errno_addrA tp) 4.

  

  Definition gz_xsysA (tp : word) (a : Z) : Prop :=
    sys_fpA a \/ (errno_addrA tp <= a < errno_addrA tp + 4) \/ sched_fp a.

  

  Definition gz_dpostA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
      (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (B : Z)
      (RNG' : footprint) : Prop :=
    fpk L RNG RNG'
    /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rauxv_okA m' B
    /\ AHEAPS L RNG' (psa_m st') (gz_blocksA LB LBL' FK) m' /\ LibBlkMapA.lbl_relA (DState.d_blocks d') LBL'
    /\ apresS (gz_blocksA LB LBL FK) (bv_unsigned sp) (fun a => X a \/ gz_xsysA tp a) m m'
    /\ sys_cellsA m' (DslZlibS.zt_sys (DState.d_t d'))
    /\ rw_cells psegsS m' (errno_addrA tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))]
    /\ sched_rep m' d'
    /\ (forall k, In k LBL -> In k LBL' \/ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a))
    /\ rt_cellsS m' /\ glob_shzS m'
    /\ stk_shz0 psegsS m' (bv_unsigned sp) D /\ stk_shw psegsS m' (bv_unsigned sp) D.

   
  Definition gz_ids_okA (bl : list (N * (aptrA * Z))) (n : Z) : Prop :=
    Forall (fun x => Z.of_N (fst x) < n) bl /\ List.NoDup (map fst bl).

   
  Definition gz_xpreA (TICKS : Z) (L : alayout) (d : DSA) (ra sp tp : word) (fc : bv 32) (m : mem) (B : Z) : Prop :=
    tp = Z_to_bv 64 RATPA /\ bv_unsigned sp mod 16 = 0 /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ B <= 2 ^ 47 /\ GzLocaleP.LOCALE_OK psegsS m tp
    /\ 0 <= DState.d_sched32 d < 2 ^ 32 /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + TICKS < 2 ^ 31
    /\ Forall (fun b => 0 <= b < 256) (DState.d_cfg d)
    /\ gz_ids_okA (DState.d_blocks d) (DState.d_alloc_n d)
     
    /\ bv_unsigned sp + 16 < al_top L /\ atraces_okS L
     
    /\ aresv_okS L.

   
  Definition gz_xpostA (fc' : bv 32) : Prop := frm0 fc'.

   
  Definition gz_call_preA (D TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) : Prop :=
    gz_dpreA D L RNG m st d LB LBL FK sp tp lo B /\ gz_xpreA TICKS L d ra sp tp fc m B.
  Definition gz_call_postA (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3)
      (fc' : bv 32) (B : Z) (RNG' : footprint) : Prop :=
    gz_dpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' B RNG' /\ gz_xpostA fc'
    /\ List.NoDup (map fst (DState.d_blocks d')) /\ gz_ids_okA (DState.d_blocks d') (DState.d_alloc_n d').

  

  Definition gz_whinvA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzWriteRun.gz_wokw g
    /\ (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ L b = Some k
          /\ rw_cells psegsS m (p + 136) [c8 (gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in g))]).

   
  

  Definition gz_str_keptA (LBs : list ablock) (sp tp : word) (a n : Z) : Prop :=
    forall x, a <= x < a + n -> aclientS LBs (bv_unsigned sp) x /\ ~ gz_xsysA tp x.
  

  Definition gz_str_kept_roA (LBs : list ablock) (sp tp : word) (a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      (aclientS LBs (bv_unsigned sp) x /\ ~ gz_xsysA tp x)
      \/ Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
   
  Definition gz_bkeepA (d d' : DSA) (LBL : list ablk3) (X : Z -> Prop) : Prop :=
    forall (x : N) (e : aptrA * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e
      \/ (forall k, In k LBL -> fst (fst k) = fst e ->
            forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a).
   
  Definition gz_lkeepA (d d' : DSA) (LBL LBL' : list ablk3) : Prop :=
    forall (x : N) (e : aptrA * Z) (k : ablk3), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e ->
      LibBlkMapA.bmapA (DState.d_blocks d) LBL x = Some k -> In k LBL'.

   
   
  Definition gz_stk_chgA (lo sp : Z) (m m' : mem) : Prop :=
    Frame.wmono psegsS m m' /\ (forall x : word, ~ (lo <= bv_unsigned x < sp) -> m' x = m x).

  Definition GZA_AHEAP_FRAME : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z),
      AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 -> gz_stk_chgA lo sp m m' ->
      AHEAPS L RNG s LBs m'.
  Definition GZA_RAUXV_FRAME : Prop :=
    forall (m m' : mem) (B lo sp : Z),
      rauxv_okA m B -> ATOP <= lo -> sp <= B -> gz_stk_chgA lo sp m m' -> rauxv_okA m' B.
  Definition GZA_SCHED_FRAME : Prop :=
    forall (m m' : mem) (d : DSA) (lo sp : Z),
      sched_rep m d -> ATOP <= lo -> gz_stk_chgA lo sp m m' -> sched_rep m' d.
  Definition GZA_SYS_FRAME : Prop :=
    forall (D : Z) (m m' : mem) (s : SysState.sysS) (sp tp : word) (lo : Z),
      sys_preA D m s sp tp lo -> ATOP <= lo -> gz_stk_chgA lo (bv_unsigned sp) m m' -> sys_preA D m' s sp tp lo.
  Definition GZA_ERRNO_FRAME : Prop :=
    forall (D : Z) (m m' : mem) (sp tp errv : word) (lo : Z),
      errno_preA D m sp tp errv -> tp = Z_to_bv 64 RATPA -> ATOP <= lo -> gz_stk_chgA lo (bv_unsigned sp) m m' ->
      errno_preA D m' sp tp errv.
  Definition GZA_RT_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z), rt_cellsS m -> ATOP <= lo -> gz_stk_chgA lo sp m m' -> rt_cellsS m'.
  Definition GZA_GLOB_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z), glob_shzS m -> ATOP <= lo -> gz_stk_chgA lo sp m m' -> glob_shzS m'.
   
  Definition GZA_STKSH_FRAME : Prop :=
    forall (m m' : mem) (D lo sp : Z),
      stk_shz0 psegsS m sp D -> stk_shw psegsS m sp D -> ATOP <= lo -> lo <= sp - D -> sp <= 2 ^ 47 ->
      gz_stk_chgA lo sp m m' -> stk_shz0 psegsS m' sp D /\ stk_shw psegsS m' sp D.
  Definition GZA_LOCALE_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z),
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATPA) -> ATOP <= lo -> gz_stk_chgA lo sp m m' ->
      GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATPA).

   
  Definition GZA_PRE_FRAME : Prop :=
    forall (D TICKS : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z),
      gz_call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      lo <= bv_unsigned sp - D -> mem_inv psegsS m' -> gz_stk_chgA lo (bv_unsigned sp) m m' ->
      gz_call_preA D TICKS L RNG m' st d LB LBL FK ra sp tp fc lo B.

   
  Lemma gz_call_preA_frame :
    GZA_AHEAP_FRAME -> GZA_RAUXV_FRAME -> GZA_SCHED_FRAME -> GZA_SYS_FRAME -> GZA_ERRNO_FRAME -> GZA_RT_FRAME ->
    GZA_GLOB_FRAME -> GZA_STKSH_FRAME -> GZA_LOCALE_FRAME -> GZA_PRE_FRAME.
  Proof.
    intros HH HA HS HY HE HR HG HK HL.
    intros D TICKS L RNG m m' st d LB LBL FK ra sp tp fc lo B PRE LD MI' CHG.
    destruct PRE as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (X1 & X2 & X3 & X4 & X5 & X6 & X7)].
    assert (LA : ATOP <= lo) by (unfold GZA_PAGE in P9; lia).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    destruct (HK m m' D lo (bv_unsigned sp) P13 P14 LA LD S47 CHG) as [K1 K2].
    split.
    - exact (conj (HH L RNG (psa_m st) _ m m' lo (bv_unsigned sp) P1 P9 S47 CHG)
              (conj P2 (conj P3 (conj (HA m m' B lo (bv_unsigned sp) P4 LA P5 CHG)
              (conj P5 (conj (HY D m m' _ sp tp lo P6 LA CHG)
              (conj (HE D m m' sp tp _ lo P7 X1 LA CHG)
              (conj (HS m m' d lo (bv_unsigned sp) P8 LA CHG)
              (conj P9 (conj MI' (conj (HR m m' lo (bv_unsigned sp) P11 LA CHG)
              (conj (HG m m' lo (bv_unsigned sp) P12 LA CHG)
              (conj K1 (conj K2 (conj P15 P16))))))))))))))).
    - subst tp.
      exact (conj eq_refl (conj X2 (conj X3 (conj X4 (conj X5
              (conj (HL m m' lo (bv_unsigned sp) X6 LA CHG) X7)))))).
  Qed.

   
   
  Definition GZA_SYS_PRE : Prop :=
    forall (D : Z) (m : mem) (s : SysState.sysS) (sp tp : word) (lo : Z),
      sys_preA D m s sp tp lo ->
      sys_cellsA m s /\ stk psegsS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D.
   
  Definition GZA_ERRNO_CELL : Prop :=
    forall (D : Z) (m : mem) (sp tp errv : word),
      errno_preA D m sp tp errv -> rw_cells psegsS m (errno_addrA tp) [C4 errv].
   
  Definition GZA_AHEAP_BELOW : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
      AHEAPS L RNG s LBs m -> In b LBs -> 0 <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP.
   
  Definition GZA_AHEAP_FP : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3),
      AHEAPS L RNG s LBs m -> In (to_ablockS k) LBs ->
      rng RNG (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k)
      /\ rng RNG (shadow_of (LibBlkMapA.ab3_addr k))
                 (Z.of_nat (nshz (LibBlkMapA.ab3_addr k) (LibBlkMapA.ab3_size k))).
  

  Definition GZA_APRES_STK : Prop :=
    forall (LBs : list ablock) (lo sp : Z) (X : Z -> Prop) (m m' : mem),
      ATOP <= lo -> (forall b, In b LBs -> ab_addr b + ab_size b <= ATOP) -> gz_stk_chgA lo sp m m' ->
      apresS LBs sp X m m'.
   
  Definition GZA_RT_SHBASE : Prop := forall m : mem, rt_cellsS m -> shbase_ok psegsS m.
   
  Definition GZA_ERRNO_SHZ : Prop :=
    forall m : mem, glob_shzS m -> shz psegsS m (errno_addrA (Z_to_bv 64 RATPA)) 4.

   
   
  Definition gz_wr_okA (LBs : list ablock) (lo sp : Z) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ (exists k : ablk3, In (to_ablockS k) LBs
                            /\ LibBlkMapA.ab3_addr k <= fst iv
                            /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)) W.

  Definition GZA_AHEAP_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> AHEAPS L RNG s LBs m'.
   
  Definition GZA_RAUXV_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (B : Z),
      rauxv_okA m B -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 -> sp <= B ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> rauxv_okA m' B.
  Definition GZA_SCHED_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (d : DSA),
      sched_rep m d -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> sched_rep m' d.
  Definition GZA_SYS_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (z : SysState.sysS),
      sys_cellsA m z -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> sys_cellsA m' z.
   
  Definition GZA_ERRNO_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp errv : word),
      rw_cells psegsS m (errno_addrA tp) [C4 errv] -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> tp = Z_to_bv 64 RATPA ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W ->
      rw_cells psegsS m' (errno_addrA tp) [C4 errv].
  Definition GZA_RT_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      rt_cellsS m -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> rt_cellsS m'.
  Definition GZA_GLOB_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      glob_shzS m -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W -> glob_shzS m'.
   
  Definition GZA_STKSH_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (D : Z),
      stk_shz0 psegsS m sp D -> stk_shw psegsS m sp D -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> lo <= sp - D ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W ->
      stk_shz0 psegsS m' sp D /\ stk_shw psegsS m' sp D.
  Definition GZA_LOCALE_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W ->
      GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATPA).

  

   
  Definition GZA_RAUXV_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem) (B : Z),
      rauxv_okA m B -> apresS LBs sp (fun _ => False) m m' -> sp <= B -> rauxv_okA m' B.
  Definition GZA_SCHED_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem) (d : DSA),
      sched_rep m d -> apresS LBs sp (fun _ => False) m m' -> sched_rep m' d.
  Definition GZA_SYS_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem) (z : SysState.sysS),
      sys_cellsA m z -> apresS LBs sp (fun _ => False) m m' -> sys_cellsA m' z.
   
  Definition GZA_ERRNO_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem) (tp errv : word),
      rw_cells psegsS m (errno_addrA tp) [C4 errv] -> apresS LBs sp (fun _ => False) m m' ->
      tp = Z_to_bv 64 RATPA -> rw_cells psegsS m' (errno_addrA tp) [C4 errv].
  Definition GZA_GLOB_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem),
      glob_shzS m -> apresS LBs sp (fun _ => False) m m' -> glob_shzS m'.
   
  Definition GZA_STKSH_KEEP : Prop :=
    forall (LBs : list ablock) (sp : Z) (m m' : mem) (sp' D : Z),
      stk_shz0 psegsS m sp' D -> stk_shw psegsS m sp' D -> apresS LBs sp (fun _ => False) m m' ->
      ATOP <= sp' - D -> sp' <= 2 ^ 47 -> stk_shz0 psegsS m' sp' D /\ stk_shw psegsS m' sp' D.
   
  Definition GZA_RT_HEAP : Prop :=
    forall (L L' : alayout) (RNG RNG' : footprint) (s s' : astateA) (LBs LBs' LBc : list ablock) (sp : Z) (m m' : mem),
      AHEAPS L RNG s LBs m -> AHEAPS L' RNG' s' LBs' m' -> apresS LBc sp (fun _ => False) m m' ->
      rt_cellsS m -> rt_cellsS m'.

   
  Definition GZA_APRES_TRANS : Prop :=
    forall (LBs : list ablock) (sp : Z) (X : Z -> Prop) (m1 m2 m3 : mem),
      apresS LBs sp X m1 m2 -> apresS LBs sp X m2 m3 -> apresS LBs sp X m1 m3.
  Definition GZA_APRES_MONO : Prop :=
    forall (LBs : list ablock) (sp sp' : Z) (X X' : Z -> Prop) (m m' : mem),
      apresS LBs sp X m m' -> sp <= sp' -> (forall a, X a -> X' a) -> apresS LBs sp' X' m m'.
  

  Definition GZA_APRES_DROP : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m0 : mem) (pid : aptrA) (A n : Z)
           (sp : Z) (X : Z -> Prop) (m m' : mem),
      AHEAPS L RNG s LBs m0 -> In (to_ablockS (pid, A, n)) LBs -> (forall a, A <= a < A + n -> X a) ->
      apresS (lb_remove pid LBs) sp X m m' -> apresS LBs sp X m m'.
  

  Definition GZA_APRES_FK : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (lo sp : Z) (X : Z -> Prop)
           (m m' : mem) (W : list (Z * Z)),
      AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> lo <= sp -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' ->
      Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                        \/ (al_fake L <= fst iv /\ snd iv <= al_fake L + FAKESZ)
                        \/ (shadow_of (al_fake L) <= fst iv /\ snd iv <= shadow_of (al_fake L) + FAKESZ / 8)) W ->
      (forall a, 0 <= a < 2 ^ 64 -> (in_block LBs a \/ exists a', in_fake LBs a' /\ a = shadow_of a') ->
         m' (Z_to_bv 64 a) = m (Z_to_bv 64 a)) ->
      apresS LBs sp X m m'.

   
   
  Definition GZA_APRES_CLIENT : Prop :=
    forall (LBs : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem) (a : Z),
      apresS LBs sp X m m' -> 0 <= a < 2 ^ 64 -> aclientS LBs sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsS m (Mem.wa a) <> None -> wview psegsS m' (Mem.wa a) <> None).
  

  Definition GZA_ACLIENT_ABOVE : Prop :=
    forall (LBs : list ablock) (sp a : Z), sp <= a -> a < 2 ^ 47 -> aclientS LBs sp a.
  Definition GZA_ACLIENT_STKSH : Prop :=
    forall (LBs : list ablock) (sp a : Z), ATOP <= a -> a < 2 ^ 47 -> aclientS LBs sp (shadow_of a).
   
  Definition GZA_XSYS_OFF_STKSH : Prop :=
    forall (x a : Z), gz_xsysA (Z_to_bv 64 RATPA) x -> ATOP <= a < 2 ^ 47 -> x <> shadow_of a.
   
  Definition GZA_SYS_PUSH : Prop :=
    forall (D D' : Z) (m : mem) (s : SysState.sysS) (sp tp : word) (lo q : Z),
      sys_preA D m s sp tp lo -> 0 <= D' -> 0 <= q -> bv_unsigned sp - D <= q - D' -> q <= bv_unsigned sp ->
      lo <= q -> stk psegsS m lo q -> sys_preA D' m s (Z_to_bv 64 q) tp lo.
  Definition GZA_SYS_NEXT : Prop :=
    forall (D D2 : Z) (m m' : mem) (s s' : SysState.sysS) (sp tp : word) (lo : Z),
      sys_preA D m s sp tp lo -> sys_cellsA m' s' -> stk psegsS m' lo (bv_unsigned sp) -> mem_inv psegsS m' ->
      D2 <= D -> sys_preA D2 m' s' sp tp lo.
  Definition GZA_ERRNO_PUSH : Prop :=
    forall (D D' : Z) (m : mem) (sp tp e : word) (q : Z),
      errno_preA D m sp tp e -> 0 <= q -> bv_unsigned sp - D <= q - D' -> q <= bv_unsigned sp ->
      errno_preA D' m (Z_to_bv 64 q) tp e.
  Definition GZA_ERRNO_NEXT : Prop :=
    forall (D D2 : Z) (m m' : mem) (sp tp e e' : word),
      errno_preA D m sp tp e -> rw_cells psegsS m' (errno_addrA tp) [C4 e'] -> D2 <= D ->
      errno_preA D2 m' sp tp e'.
   
  Definition GZA_ERRNO_ZAPART : Prop :=
    forall L : alayout, zapart L (errno_addrA (Z_to_bv 64 RATPA)) 4.
   
  Definition GZA_APRES_LIST : Prop :=
    forall (LBs LBs' : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem),
      apresS LBs sp X m m' ->
      (forall b, In b LBs' -> In b LBs
                 \/ exists k : ablk3, b = to_ablockS k
                      /\ forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X a) ->
      apresS LBs' sp X m m'.
  

  Definition GZA_APRES_WR : Prop :=
    forall (LBs : list ablock) (lo sp : Z) (X : Z -> Prop) (W : list (Z * Z)) (m m' : mem),
      ATOP <= lo -> (forall b, In b LBs -> ab_addr b + ab_size b <= ATOP) ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' ->
      Forall (fun iv => (lo <= fst iv /\ snd iv <= sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W ->
      apresS LBs sp X m m'.
   
  Definition GZA_SCHED_BLOCKS : Prop :=
    forall (m : mem) (d : DSA) (X : list (N * (aptrA * Z))),
      sched_rep m d -> sched_rep m (DState.sd_blocks d X).

   
  Definition gz_locale_pinA (m : mem) (tp : word) : Prop :=
    48 <= bv_unsigned tp /\ 0 <= LOCPS < 2 ^ 64
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsS m (bv_unsigned tp - 48) [C8 (Z_to_bv 64 LOCPS)]
    /\ (exists c : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsS m (LOCPS + 40) [C8 c])
    /\ (forall i, 0 <= i < 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsS (Mem.wa (LOCPS + 40 + i)) <> None).

   
  Lemma gz_locale_pin_okA : forall (m : mem) (tp : word),
    gz_locale_pinA m tp -> GzLocaleP.LOCALE_OK psegsS m tp.
  Proof.
    intros m tp (T & LR & C1 & (c & C2) & R). unfold GzLocaleP.LOCALE_OK.
    pose proof (Mem.wa_unsigned LOCPS LR) as E. unfold Mem.wa in E.
    split; [exact T|]. exists (Z_to_bv 64 LOCPS), c. rewrite E.
    split; [exact C1|]. split; [exact C2|exact R].
  Qed.

   
  Definition gz_locale_fpA (tp : word) (a : Z) : Prop :=
    (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40) \/ (LOCPS + 40 <= a < LOCPS + 48).

  

  Definition GZA_LOCPIN_APRES : Prop :=
    forall (LBs : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem),
      gz_locale_pinA m (Z_to_bv 64 RATPA) -> apresS LBs sp X m m' ->
      (forall a, gz_locale_fpA (Z_to_bv 64 RATPA) a -> ~ X a) ->
      gz_locale_pinA m' (Z_to_bv 64 RATPA).
   
  Definition GZA_LOCPIN_XSYS : Prop :=
    forall a : Z, gz_locale_fpA (Z_to_bv 64 RATPA) a -> ~ gz_xsysA (Z_to_bv 64 RATPA) a.
  Definition GZA_LOCPIN_FRAME : Prop :=
    forall (m m' : mem) (lo sp : Z),
      gz_locale_pinA m (Z_to_bv 64 RATPA) -> ATOP <= lo -> gz_stk_chgA lo sp m m' ->
      gz_locale_pinA m' (Z_to_bv 64 RATPA).
  Definition GZA_LOCPIN_WR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)),
      gz_locale_pinA m (Z_to_bv 64 RATPA) -> AHEAPS L RNG s LBs m -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_wr_okA LBs lo sp W ->
      gz_locale_pinA m' (Z_to_bv 64 RATPA).

  

  Definition GZA_APRES_SHIFT : Prop :=
    forall (LBs : list ablock) (lo spk sp : Z) (X X' : Z -> Prop) (m m' : mem),
      ATOP <= lo -> lo <= spk <= sp -> (forall b, In b LBs -> ab_addr b + ab_size b <= ATOP) ->
      apresS LBs spk X m m' -> (forall a, X a -> X' a \/ (spk <= a < sp)) -> apresS LBs sp X' m m'.

   
  Definition GZA_AHEAP_POS : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
      AHEAPS L RNG s LBs m -> In b LBs -> 0 < ab_addr b.
   
  Definition GZA_ACLIENT_HEAP : Prop :=
    forall (LBs : list ablock) (sp a : Z) (k : ablk3),
      In (to_ablockS k) LBs -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
      aclientS LBs sp a.

  

  Definition GZA_AHEAP_EWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (tp : word),
      AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      AHEAPS L RNG s LBs m'.
  Definition GZA_RAUXV_EWR : Prop :=
    forall (m m' : mem) (B : Z) (tp : word),
      rauxv_okA m B -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      rauxv_okA m' B.
  Definition GZA_SCHED_EWR : Prop :=
    forall (m m' : mem) (d : DSA) (tp : word),
      sched_rep m d -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      sched_rep m' d.
  Definition GZA_SYS_EWR : Prop :=
    forall (m m' : mem) (z : SysState.sysS) (tp : word),
      sys_cellsA m z -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      sys_cellsA m' z.
  Definition GZA_RT_EWR : Prop :=
    forall (m m' : mem) (tp : word),
      rt_cellsS m -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      rt_cellsS m'.
  Definition GZA_GLOB_EWR : Prop :=
    forall (m m' : mem) (tp : word),
      glob_shzS m -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      glob_shzS m'.
   
  Definition GZA_STKSH_EWR : Prop :=
    forall (m m' : mem) (sp D : Z) (tp : word),
      stk_shz0 psegsS m sp D -> stk_shw psegsS m sp D -> ATOP <= sp - D -> sp <= 2 ^ 47 ->
      tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      stk_shz0 psegsS m' sp D /\ stk_shw psegsS m' sp D.
  Definition GZA_LOCPIN_EWR : Prop :=
    forall (m m' : mem) (tp : word),
      gz_locale_pinA m tp -> tp = Z_to_bv 64 RATPA ->
      Frame.munch [(errno_addrA tp, errno_addrA tp + 4)] m m' -> Frame.wmono psegsS m m' ->
      gz_locale_pinA m' tp.
   
  Definition GZA_SCHED_T : Prop :=
    forall (m : mem) (d d' : DSA),
      sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d -> DState.d_alloc_n d' = DState.d_alloc_n d ->
      DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.

   
  Definition GZA_XSYS_BELOW : Prop :=
    forall x : Z, gz_xsysA (Z_to_bv 64 RATPA) x -> x < ATOP.
   
  Definition GZA_AHEAP_OFF_SHADOW : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3) (a : Z),
      AHEAPS L RNG s LBs m -> In (to_ablockS k) LBs -> 0 <= a < 2 ^ 47 ->
      ~ (LibBlkMapA.ab3_addr k <= shadow_of a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).

  

  

  Definition gz_swr_okA (LBs : list ablock) (lo sp : Z) (tp : word) (W : list (Z * Z)) : Prop :=
    Forall (fun iv => (lo <= fst iv /\ snd iv <= sp)
                      \/ (exists k : ablk3, In (to_ablockS k) LBs
                            /\ LibBlkMapA.ab3_addr k <= fst iv
                            /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W.

  Definition GZA_AHEAP_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA -> ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W -> AHEAPS L RNG s LBs m'.
  Definition GZA_RAUXV_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word) (B : Z),
      rauxv_okA m B -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 -> sp <= B ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W -> rauxv_okA m' B.
  Definition GZA_SCHED_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word) (d : DSA),
      sched_rep m d -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W -> sched_rep m' d.
  Definition GZA_RT_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      rt_cellsS m -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W -> rt_cellsS m'.
  Definition GZA_GLOB_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      glob_shzS m -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA -> ATOP + GZA_PAGE <= lo ->
      sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W -> glob_shzS m'.
  Definition GZA_STKSH_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word) (D : Z),
      stk_shz0 psegsS m sp D -> stk_shw psegsS m sp D -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA ->
      ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 -> lo <= sp - D ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W ->
      stk_shz0 psegsS m' sp D /\ stk_shw psegsS m' sp D.
  Definition GZA_LOCPIN_SWR : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m m' : mem) (lo sp : Z)
           (W : list (Z * Z)) (tp : word),
      gz_locale_pinA m tp -> AHEAPS L RNG s LBs m -> tp = Z_to_bv 64 RATPA ->
      ATOP + GZA_PAGE <= lo -> sp <= 2 ^ 47 ->
      Frame.munch W m m' -> Frame.wmono psegsS m m' -> gz_swr_okA LBs lo sp tp W ->
      gz_locale_pinA m' tp.

   
  Definition GZA_SYS_FP_RANGE : Prop :=
    forall a : Z, TrampSysStmt.PLAN_TAB SYS_B <= a < TrampSysStmt.SYS_END SYS_B -> sys_fpA a.
   
  Definition GZA_AHEAP_XSYS : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock) (a : Z),
      AHEAPS L RNG s LBs m -> In b LBs -> ab_addr b <= a < ab_addr b + ab_size b ->
      ~ (sys_fpA a \/ errno_addrA (Z_to_bv 64 RATPA) <= a < errno_addrA (Z_to_bv 64 RATPA) + 4).
   
  Definition GZA_ERRNO_AMEM : Prop :=
    amem_rng (errno_addrA (Z_to_bv 64 RATPA)) 4.

   
  Definition GZA_AHEAP_BLK_EQ : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k1 k2 : ablk3) (a : Z),
      AHEAPS L RNG s LBs m -> In (to_ablockS k1) LBs -> In (to_ablockS k2) LBs ->
      LibBlkMapA.ab3_addr k1 <= a < LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 ->
      LibBlkMapA.ab3_addr k2 <= a < LibBlkMapA.ab3_addr k2 + LibBlkMapA.ab3_size k2 -> k1 = k2.
   
  Definition GZA_AHEAP_OFF_XSYS : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock) (a : Z),
      AHEAPS L RNG s LBs m -> In b LBs -> ab_addr b <= a < ab_addr b + ab_size b ->
      ~ gz_xsysA (Z_to_bv 64 RATPA) a.

   
  Definition GZA_ERRNO_ALIGN : Prop := errno_addrA (Z_to_bv 64 RATPA) mod 4 = 0.
   
  Definition GZA_AHEAP_OFF_LOCALE : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock) (a : Z),
      AHEAPS L RNG s LBs m -> In b LBs -> ab_addr b <= a < ab_addr b + ab_size b ->
      ~ gz_locale_fpA (Z_to_bv 64 RATPA) a.
   
  Definition GZA_AHEAP_ID_EQ : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k1 k2 : ablk3),
      AHEAPS L RNG s LBs m -> In (to_ablockS k1) LBs -> In (to_ablockS k2) LBs ->
      fst (fst k1) = fst (fst k2) -> k1 = k2.

  

  Definition gz_whinv_cA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    GzWriteRun.gz_wokwc g
    /\ (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ L b = Some k
          /\ rw_cells psegsS m (p + 136) [c8 (gz_ptr_val (LibBlkMapA.ab3_addr k) (gz_next_in g))]).
   
  Lemma gz_whinv_c_ofA : forall (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst),
    gz_whinvA m L p g -> gz_whinv_cA m L p g.
  Proof. intros m L p g [W C]. split; [exact (GzWriteRun.gz_wokw_wokwc g W) | exact C]. Qed.

  

   
  Definition GZA_AHEAP_WIN : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3) (B n : Z),
      AHEAPS L RNG s LBs m -> In (to_ablockS k) LBs ->
      LibBlkMapA.ab3_addr k <= B -> B + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 < n ->
      asan_win m B n /\ win_shad_rng RNG B n.
   
  Definition GZA_SYS_WIN : Prop :=
    forall (L : alayout) (RNG : footprint) (m : mem) (lo : Z),
      gz_fp0A L RNG lo -> glob_shzS m ->
      asan_win m (TrampSysStmt.PLAN_TAB SYS_B) (TrampSysStmt.SYS_END SYS_B - TrampSysStmt.PLAN_TAB SYS_B)
      /\ win_shad_rng RNG (TrampSysStmt.PLAN_TAB SYS_B)
            (TrampSysStmt.SYS_END SYS_B - TrampSysStmt.PLAN_TAB SYS_B).
   
  Definition GZA_AHEAP_ABOVE_IMG : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (b : ablock),
      AHEAPS L RNG s LBs m -> In b LBs -> img_hi <= ab_addr b.

  

  Definition GZA_AHEAP_IMEM : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
      AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m.

  

  Definition GZA_RT_CELLS : Prop :=
    forall (m : mem), rt_cellsS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m.

  

  Definition GZA_AHEAP_FAKE : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
      AHEAPS L RNG s LBs m ->
      AFake_iface.afake_rng L RNG /\ amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0.

  

  Definition GZA_AHEAP_ENV : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
      AHEAPS L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv m.

  

  Definition GZA_RT_SSP : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem),
      AHEAPS L RNG s LBs m -> exists canary : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.ssp_cells m canary.

   
  Definition GZA_AHEAP_BLK_SH : Prop :=
    forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3) (P n : Z),
      AHEAPS L RNG s LBs m -> In (to_ablockS k) LBs ->
      LibBlkMapA.ab3_addr k <= P -> P + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 < n ->
      shz psegsS m P n.

  

  Definition GZA_GLOB_PFX : Prop :=
    forall (L : alayout) (RNG : footprint) (m : mem) (lo : Z),
      gz_fp0A L RNG lo -> glob_shzS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeSnp6a.pfx_ok RNG m.
End GzCallA.
