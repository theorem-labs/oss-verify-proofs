(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzPrintf_m GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP GzVacatePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA Callee6a CalleeF6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzEntryKitAU GzDpostSeqAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfVacateSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_memmoveWAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfVacateWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftThenA GzLeafKeepAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDirectPfSAUK.
From stdpp Require base.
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

 
 
 
Local Lemma gzv_cellsA : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsAUS m (p + 40) [C4 (Z_to_bv 64 (gz_size g))]
  /\ rw_cells psegsAUS m (p + 48) [C8 (Z_to_bv 64 ia)]
  /\ rw_cells psegsAUS m (p + 136)
       [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)))]
  /\ rw_cells psegsAUS m (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 7 1 Hc) as K7.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 9 1 Hc) as K9.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 26 1 Hc) as K26.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 27 1 Hc) as K27.
  split; [exact K7|]. split; [exact K9|]. split; [exact K26 | exact K27].
Qed.

 
 
 
Local Lemma gzv_cb_flat3A : forall (m : mem) A n1 n2 n3 l1 l2 l3,
  rw_cells psegsAUS m A [CB n1 l1; CB n2 l2; CB n3 l3] -> rw_cells psegsAUS m A [CB (n1 + n2 + n3) (l1 ++ l2 ++ l3)].
Proof.
  intros m A n1 n2 n3 l1 l2 l3 [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & W3 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app; lia | exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize] in Hw |- *. replace (n1 + n2 + n3 + 0)%nat with (n1 + (n2 + (n3 + 0)))%nat by lia. exact Hw.
Qed.

Local Lemma gzv_cb_cut2A : forall (m : mem) A n (l : list byte) k,
  rw_cells psegsAUS m A [CB n l] -> (k <= n)%nat -> rw_cells psegsAUS m A [CB k (firstn k l); CB (n - k) (skipn k l)].
Proof.
  intros m A n l k [[Hwf Hb] Hw] Hk. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. split; [lia|]. split; [lia | exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite app_nil_r in Hb. rewrite app_nil_r, firstn_skipn. exact Hb.
  - cbn [cells_size csize] in Hw |- *. replace (k + (n - k + 0))%nat with (n + 0)%nat by lia. exact Hw.
Qed.

Local Lemma gzv_cb_twoA : forall (m : mem) A k n (l1 l2 : list byte),
  rw_cells psegsAUS m A [CB k l1; CB n l2] -> rw_cells psegsAUS m A [CB k l1] /\ rw_cells psegsAUS m (A + Z.of_nat k) [CB n l2].
Proof.
  intros m A k n l1 l2 H.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m A _ 0 1 H) as H0.
  pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m A _ 1 1 H) as H1.
  cbn [firstn skipn cells_size csize Z.of_nat] in H0, H1.
  rewrite Z.add_0_r in H0. rewrite Nat.add_0_r in H1. exact (conj H0 H1).
Qed.

Local Lemma gzv_cb_cons0A : forall (m : mem) A cs, rw_cells psegsAUS m A cs -> rw_cells psegsAUS m A (CB 0 [] :: cs).
Proof.
  intros m A cs [[Hwf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [reflexivity | exact Hwf].
  - cbn [cells_bytes cbytes app]. exact Hb.
  - cbn [cells_size csize]. exact Hw.
Qed.

 
 
 
Local Lemma gzv_owned0A : forall g b (s : list Z), gz_in g = Some (b, s) -> stdpp.base.NoDup (gz_blks g) ->
  forall b0, In b0 (GzStateBlkA.gz_ownedA (gz_set_in None g)) -> In b0 (GzStateBlkA.gz_ownedA g) /\ b0 <> b.
Proof.
  intros g b s Hin ND b0 Hb0.
  apply (proj1 (stdpp.base.NoDup_ListNoDup _)) in ND.
  assert (EB : gz_blks g = gz_self g :: gz_path_blk g :: b
                 :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                     ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g))).
  { unfold gz_blks. rewrite Hin. reflexivity. }
  change (GzStateBlkA.gz_ownedA (gz_set_in None g))
    with (gz_path_blk g :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                            ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g)))
    in Hb0.
  unfold GzStateBlkA.gz_ownedA. rewrite EB. cbn [tl].
  rewrite EB in ND.
  apply NoDup_cons_iff in ND as [_ ND1].
  apply NoDup_cons_iff in ND1 as [N2 ND2].
  apply NoDup_cons_iff in ND2 as [N3 _].
  destruct Hb0 as [E | H].
  - subst b0. split; [left; reflexivity|]. intros E. apply N2. left. symmetry. exact E.
  - split; [right; right; exact H|]. intros E. subst b0. exact (N3 H).
Qed.

 
Local Lemma gzv_shadow_belowA : forall a lo, 0 <= a < 2 ^ 47 -> 2 ^ 46 <= lo -> shadow_of a < lo.
Proof.
  intros a lo Ha Hl. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PinnedWriteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipPrintfVacateSpecAU.
Section GzVacatePfA.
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
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation VDEPTH :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
       TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A).

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.

   
  Lemma gzv_depth_geA : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.AMEMMOVE_STACK_SA <= VDEPTH.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteDSAU.GZVACATE_FRAME_AU. lia.
  Qed.

   
  Lemma gzv_entryA : forall T L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 80 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - VDEPTH
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    pose proof gzv_depth_geA as DG.
    eapply GzEntryKitAU.gz_entryA with (D := VDEPTH) (K := 80); try eassumption.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.AMEMMOVE_STACK_SA in DG. lia.
  Qed.

   
  Lemma gzv_sp47A : forall T L RNG m st d LB LBL FK ra sp tp fc lo B,
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B -> bv_unsigned sp <= 2 ^ 47.
  Proof.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B [(P1 & P2 & P3 & P4 & P5 & _) (X1 & X2 & X3 & X4 & X5 & _)]. lia.
  Qed.

  #[local] Abbreviation whandle_cA := (GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Abbreviation VPOST :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_postA rc AHEAPS apresS sched_rep sched_fp rauxv_okA
       sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep VDEPTH).

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L_AIMG : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
   
  Hypothesis FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  Local Lemma gzv_word_eq : forall (w : word) z, bv_unsigned w = z -> w = Z_to_bv 64 z.
  Proof. intros w z H. subst z. symmetry. apply Z_to_bv_bv_unsigned. Qed.

   
  Lemma gzv_in_blocksA : forall (LB LBL : list ablk3) (FK : list ablock) k, In k LBL ->
    In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK).
  Proof.
    intros LB LBL FK k Hk. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk.
  Qed.

   
  Lemma gzv_posA : forall T L RNG m st d LB LBL FK ra sp tp fc lo B k,
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B -> In k LBL ->
    AddrAUS.img_hi <= LibBlkMapA.ab3_addr k.
  Proof.
    intros T L RNG m st d LB LBL FK ra sp tp fc lo B k [(HA & _) _] Hk.
    exact (L_AIMG L RNG _ _ m (GzCallAU.to_ablockS k) HA (gzv_in_blocksA LB LBL FK k Hk)).
  Qed.

   
   
   
  Lemma gzv_ret0_postA : forall T L RNG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (F : bvmap 5 word) (fc : bv 32) (m m' : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (lo B p : Z) (g : gzst) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    whandle_cA m d LBL p g ->
    munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m' -> Frame.wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    stk psegsAUS m' lo (bv_unsigned sp) ->
    GzCallAU.gz_whinv_cA psegsAUS m' (Lof d LBL) p g -> GzCallAU.gz_whinvA psegsAUS m' (Lof d LBL) p g ->
    VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d ((0, g), d) st RNG
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc ra) fc None m' (seg_rom psegsAUS)).
  Proof.
    intros T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' st d LB LBL FK lo B p g
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hpre HWc MU WM MI' ST' WIc WI.
    pose proof HWc as (HMODE & HREP & HHAVE & _ & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    assert (CHG : chg lo (bv_unsigned sp) m m')
      by (apply (GzEntryKitAU.gz_chg_of_munchA m m' lo (bv_unsigned sp) 80); [lia | lia | exact MU | exact WM]).
    assert (REP' : repA m' (Lof d LBL) p g).
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH HREP
               (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_postA. cbv beta iota.
    unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [eapply GzDpostSeqAU.gz_call_post_frameA; eassumption|].
    split; [intros x e He; left; exact He|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split; [exact (conj HMODE (conj REP' (conj HHAVE (conj WIc HIH))))|].
    split; [split; intros b s Hb; exists s; (split; [exact Hb | reflexivity])|].
    split; [lia|].
    split; [intros _; exact (conj HMODE (conj REP' (conj HHAVE (conj WI HIH)))) | intros Hz; exfalso; exact (Hz eq_refl)].
  Qed.

   
   
   
  Lemma gzv_null_routeA : forall T L RNG
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> whandle_cA m d LBL p g -> gz_size g <> 0 ->
    gz_next_in g = GpAt 0 -> gz_avail_in g = 0 ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA RESV g d) st
      (VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_vacate) fc None m (seg_rom psegsAUS)).
  Proof.
    intros T L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 HW HSZ HNX HAV Hpre.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { unfold GzPrintf_m.vacate_x. rewrite HNX. reflexivity. }
    pose proof HW as HW0.
    destruct HW0 as (HMODE & HREP & HHAVE & (HWOK & H136) & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    pose proof HREP as HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (ks & Hks & HAs & HNs) & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (KSL : In ks LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | left; reflexivity | exact Hks]).
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ks Hpre KSL) as PPOS.
    rewrite HAs in PPOS.
    assert (C0 : rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 0)]) by (rewrite HNX in C136; exact C136).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (apply Z_to_bv_bv_unsigned).
    match goal with |- ExecF.evtF _ _ ?Q _ => set (QQ := Q) end.
    rewrite <- ESP.
    apply (GzipPrintfVacateWalkAU.gzvac_null_walkA RNG QQ ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m p (bv_unsigned sp) lo).
    - lia.
    - lia.
    - exact Ha0.
    - exact C0.
    - exact BLK.
    - exact FPA.
    - exact SB.
    - exact FIMG.
    - exact ST.
    - exact LOA.
    - lia.
    - exact SPH.
    - eapply ExecF.rng_sub; [exact FSTK | lia | lia].
    - lia.
    - exact MI.
    - intros sp' a0' a1' m' Esp Ea0 MU WM MI' ST' C136m.
      apply ExecF.evtF_done. unfold QQ.
      apply gzv_word_eq in Esp. rewrite ESP in Esp. subst sp'.
      apply gzv_word_eq in Ea0. subst a0'.
      assert (WIc' : GzCallAU.gz_whinv_cA psegsAUS m' (Lof d LBL) p g).
      { split; [exact HWOK|]. intros _. exists bi, si, ki. split; [exact Hin|]. split; [exact Hki|].
        rewrite HNX. exact C136m. }
      assert (WI' : GzCallAU.gz_whinvA psegsAUS m' (Lof d LBL) p g).
      { split; [| exact (proj2 WIc')].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_strict; [exact HWOK|]. intros _. split.
        - intros a' E. rewrite HNX in E. injection E as <-. split; [reflexivity | exact HAV].
        - intros q E. rewrite HNX in E. discriminate E. }
      exact (gzv_ret0_postA T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' st d LB LBL FK lo B p g
               t0 t1 t2 a1' a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hpre HW MU WM MI' ST' WIc' WI').
  Qed.

   
   
   
  Lemma gzv_room_routeA : forall T L RNG
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B q : Z),
    bv_unsigned a0 = p -> whandle_cA m d LBL p g -> gz_size g <> 0 ->
    gz_next_in g = GpBuf q -> q + gz_avail_in g <= gz_size g ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA RESV g d) st
      (VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_vacate) fc None m (seg_rom psegsAUS)).
  Proof.
    intros T L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B q Ha0 HW HSZ HNX ROOM Hpre.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (0, g) d st).
    { unfold GzPrintf_m.vacate_x. rewrite HNX. rewrite (proj2 (Z.leb_le _ _) ROOM). reflexivity. }
    pose proof HW as HW0.
    destruct HW0 as (HMODE & HREP & HHAVE & (HWOK & H136) & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    pose proof HREP as HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (ks & Hks & HAs & HNs) & Hc & _ & _ & _ & _ & Hrg & Hrest & _ & _ & _ & BLK).
    assert (KSL : In ks LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | left; reflexivity | exact Hks]).
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ks Hpre KSL) as PPOS.
    rewrite HAs in PPOS.
     
    assert (HBU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ).
    destruct Hrest as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf HBU) as [Hbi _].
    rewrite Hin in Hbi.
    destruct Hbi as ((ki' & Hki' & HAi & HNi) & _ & _ & _ & (_ & AMi)).
    rewrite Hki in Hki'. injection Hki' as <-.
    unfold amem_rng, SHB, HIGHMEM_LO in AMi.
     
    assert (KIL : In ki LBL).
    { eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | | exact Hki].
      unfold gz_blks. rewrite Hin. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ki Hpre KIL) as IPOS.
    rewrite HAi in IPOS.
    assert (IH0 : 0 < AddrAUS.img_hi) by (vm_compute; reflexivity).
     
    pose proof HWOK as HWOK0.
    destruct HWOK0 as [[HM0 [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX].
    destruct (S1 HSZ) as (E1 & E2 & HNI & E4 & E5).
    assert (Q0 : 0 <= q).
    { destruct HNI as [(a' & E) | [(A0 & q' & E & Q1) | (q' & E & Q1 & A1 & A2)]]; rewrite HNX in E;
        [discriminate E | injection E as <-; lia | injection E as <-; lia]. }
    unfold gz_ranges in Hrg.
    destruct Hrg as (_ & _ & _ & _ & HSZr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAVr & _).
    assert (AVB : 0 <= gz_avail_in g < 2 ^ 32) by exact HAVr.
    assert (SZB : 0 <= gz_size g < 2 ^ 32) by exact HSZr.
    destruct (gzv_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (C40 & C48 & _ & C144).
    assert (C136' : rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 (ia + q))]) by (rewrite HNX, HAi in C136; exact C136).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (apply Z_to_bv_bv_unsigned).
    match goal with |- ExecF.evtF _ _ ?Q _ => set (QQ := Q) end.
    rewrite <- ESP.
    apply (GzipPrintfVacateWalkAU.gzvac_room_walkA RNG QQ ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m p (ia + q) (gz_avail_in g) ia (gz_size g) (bv_unsigned sp) lo).
    - lia.
    - lia.
    - exact Ha0.
    - lia.
    - exact AVB.
    - lia.
    - exact SZB.
    - lia.
    - lia.
    - lia.
    - exact C136'.
    - exact C144.
    - exact C48.
    - exact C40.
    - exact BLK.
    - exact FPA.
    - exact SB.
    - exact FIMG.
    - exact ST.
    - exact LOA.
    - lia.
    - exact SPH.
    - eapply ExecF.rng_sub; [exact FSTK | lia | lia].
    - lia.
    - exact MI.
    - intros sp' a0' a1' a2' a3' a4' m' Esp Ea0 MU WM MI' ST' C136m C144m C48m C40m.
      apply ExecF.evtF_done. unfold QQ.
      apply gzv_word_eq in Esp. rewrite ESP in Esp. subst sp'.
      apply gzv_word_eq in Ea0. subst a0'.
      assert (WIc' : GzCallAU.gz_whinv_cA psegsAUS m' (Lof d LBL) p g).
      { split; [exact HWOK|]. intros _. exists bi, si, ki. split; [exact Hin|]. split; [exact Hki|].
        rewrite HNX, HAi. exact C136m. }
      assert (WI' : GzCallAU.gz_whinvA psegsAUS m' (Lof d LBL) p g).
      { split; [| exact (proj2 WIc')].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_strict; [exact HWOK|]. intros _. split.
        - intros a' E. rewrite HNX in E. discriminate E.
        - intros q' E _. rewrite HNX in E. injection E as <-. exact ROOM. }
      exact (gzv_ret0_postA T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' st d LB LBL FK lo B p g
               t0 t1 t2 a1' a2' a3' a4' (Z_to_bv 64 0) a6 a7 t3 t4 t5 t6 Hpre HW MU WM MI' ST' WIc' WI').
  Qed.

   
   
   
  Local Notation Tc := GzWriteSAU.GZCOMP_TICKS_AU.
   
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Hypothesis pinned_stack : GzipRuntimePinAU.stack_law psegsAUS RATPA LOCPS.
  Hypothesis HCOMP :
    @PinnedWriteAU.gz_comp_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
      sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV gz_defrep gz_infrep aclientS DEFL_DEPTH_A
      TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A.

   
  

   
  Ltac gzv_arith T :=
    lazymatch T with
    | @eq Z _ _ => idtac
    | @eq nat _ _ => idtac
    | (_ <= _)%Z => idtac
    | (_ < _)%Z => idtac
    | (_ >= _)%Z => idtac
    | (_ > _)%Z => idtac
    | (_ <= _)%nat => idtac
    | (_ < _)%nat => idtac
    | (_ >= _)%nat => idtac
    | (_ > _)%nat => idtac
    | True => idtac
    | False => idtac
    | ~ ?A => gzv_arith A
    | ?A /\ ?B => gzv_arith A; gzv_arith B
    | ?A \/ ?B => gzv_arith A; gzv_arith B
    | ?A <-> ?B => gzv_arith A; gzv_arith B
    | ?A -> ?B => gzv_arith A; gzv_arith B
    end.
  Ltac gzv_heavy T :=
    match T with
    | context [Z.to_nat _] => idtac
    | context [Nat.sub _ _] => idtac
    | context [Z.div _ _] => idtac
    | context [Z.modulo _ _] => idtac
    | context [Z.max _ _] => idtac
    | context [Z.min _ _] => idtac
    end.
  Ltac gzv_light T := gzv_arith T; tryif gzv_heavy T then fail else idtac.
  Ltac gzv_pass_arith :=
    lazymatch goal with
    | H : ?T |- _ =>
        tryif gzv_arith T
        then (revert H; gzv_pass_arith; intro H)
        else (tryif clear H then gzv_pass_arith else (revert H; gzv_pass_arith; intro H))
    | _ => idtac
    end.
  Ltac gzv_pass_light :=
    lazymatch goal with
    | H : ?T |- _ =>
        tryif gzv_light T
        then (revert H; gzv_pass_light; intro H)
        else (tryif clear H then gzv_pass_light else (revert H; gzv_pass_light; intro H))
    | _ => idtac
    end.
  Ltac gzv_lia := first [ solve [ gzv_pass_light; lia ] | solve [ gzv_pass_arith; lia ] | lia ].

   
   
   
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation GZCOMP_D :=
    (GzWriteSAU.GZCOMP_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
       STRERR_DEPTH_A ERRNO_DEPTH_A).
  #[local] Abbreviation CPOSTC :=
    (@GzWriteSAU.gz_c_post_cAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep).

   
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallAU.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis LPF : @GzCallAU.GZA_LOCPIN_FRAME rc psegsAUS RATPA LOCPS.
   
  Hypothesis DCOMP : 0 < GZCOMP_D /\ GZCOMP_D mod 8 = 0.

   
  Local Definition vacA_tail (pr : Z * gzst * list Z) : Z * gzst :=
    let '(_, g1, _) := pr in
    if gz_avail_in g1 =? 0 then (0, gz_set_next_in (GpBuf 0) g1) else
    let bs := GzPrintf_m.gzv_inb g1 in
    let moved := firstn (Z.to_nat (gz_avail_in g1))
                   (skipn (Z.to_nat (match gz_next_in g1 with GpBuf k => k | GpAt _ => 0 end)) bs) in
    (if gz_size g1 <? gz_avail_in g1 then 1 else 0,
     gz_set_next_in (GpBuf 0) (GzPrintf_m.gzv_set_inb (moved ++ skipn (length moved) bs) g1)).

   
   
   
  Local Ltac gzv_sz := cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 firstn skipn app] in *; gzv_lia.

  Local Lemma gzv_cells_set136A : forall (m m2 : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      (v : Z),
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gz_avail_in g = 0 ->
    munch [(p + 136, p + 144)] m m2 -> Frame.wmono psegsAUS m m2 ->
    rw_cells psegsAUS m2 (p + 136) [C8 (Z_to_bv 64 v)] ->
    rw_cells psegsAUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
  Proof.
    intros m m2 p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v Hc A0 MU WM K.
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (AG : forall i j,
              (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                         < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                         0 <= a < 2 ^ 64 /\ ~ (p + 136 <= a < p + 144)) ->
              rw_cells psegsAUS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
    { intros i j HA.
      apply (GzStateP.rw_cells_agree psegsAUS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsAUS m p cs i j Hc) WM).
      intros a Ha. destruct (HA a Ha) as (R & N1). apply MU. cbn [outside].
      rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia. }
    assert (S0 : rw_cells psegsAUS m2 (p + 0) (firstn 26 cs)).
    { refine (AG 0%nat 26%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    assert (S27 : rw_cells psegsAUS m2 (p + 144) (skipn 27 cs)).
    { refine (AG 27%nat 40%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    rewrite Z.add_0_r in S0.
    set (cs' := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
    assert (K' : rw_cells psegsAUS m2 (p + 136) (firstn 1 (skipn 26 cs'))).
    { change (rw_cells psegsAUS m2 (p + 136)
                [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then v else GzStateP.gz_ptr_val ia (gz_next_in g)))]).
      rewrite A0. exact K. }
    change cs' with (firstn 26 cs' ++ (firstn 1 (skipn 26 cs') ++ skipn 27 cs')).
    apply (GzDirectPfSAUK.rw_cells_app_atD m2 p _ _ (p + 136)); [exact S0 | | unfold cs'; gzv_sz].
    apply (GzDirectPfSAUK.rw_cells_app_atD m2 (p + 136) _ _ (p + 144)); [exact K' | exact S27 | unfold cs'; gzv_sz].
  Qed.

   
  

   
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  Local Lemma gzv_post_seq_loA : forall (D Dk TICKS : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (ra sp sp_k tp : word) (fc fc' : bv 32) (lo B : Z)
      (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint)
      (W1 W2 : list (Z * Z)),
    call_preA D TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    bv_unsigned sp_k < bv_unsigned sp -> bv_unsigned sp_k - Dk = bv_unsigned sp - D -> 0 < Dk ->
    bv_unsigned sp_k mod 8 = 0 ->
    munch W1 m m1 -> Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp_k) (bv_unsigned sp) X W1 ->
    call_postA Dk sp_k tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    munch W2 m2 m' -> Frame.wmono psegsAUS m2 m' ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL' FK) lo (bv_unsigned sp) X W2 ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ (bv_unsigned sp_k <= a < bv_unsigned sp)) ->
    (forall a, bv_unsigned sp_k <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros D Dk TICKS L RNG m st d LB LBL FK ra sp sp_k tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' RNG' W1 W2
      Hpre HK HDK HD0 H8 MU1 WM1 OK1 Hpost MU2 WM2 OK2 MI' ST' XS XSH.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (@ATOP_lo rc) as ALO.
    assert (PG : ATOP + 4096 <= lo) by exact P9.
    set (spk := bv_unsigned sp_k) in *. set (spz := bv_unsigned sp) in *.
    assert (S47 : spz <= 2 ^ 47) by gzv_lia.
    assert (PGK : ATOP + GzCallAU.GZA_PAGE <= spk) by (unfold GzCallAU.GZA_PAGE; gzv_lia).
    assert (BLW : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb)))).
    pose proof (GzDpostSeqAU.wfx_wr_okA _ spk spk spz X W1 ltac:(gzv_lia) OK1) as WO1.
    pose proof (GzDpostSeqAU.wfx_wr_okA _ lo lo spz X W2 ltac:(gzv_lia) OK2) as WO2L.
     
    assert (SK0 : GzDpostSeqAU.shok psegsAUS m (spz - D) D) by exact (conj P13 P14).
    assert (SK1 : GzDpostSeqAU.shok psegsAUS m (spz - (spz - spk)) (spz - spk))
      by (apply (GzDpostSeqAU.shok_sub psegsAUS m (spz - D) D (spz - (spz - spk)) (spz - spk) SK0); gzv_lia).
    destruct SK1 as [A1 A2].
    destruct (W_STKSH L RNG _ _ m m1 spk spz W1 (spz - spk) A1 A2 P1 PGK S47 ltac:(gzv_lia) MU1 WM1 WO1) as [B1 B2].
    assert (SK2 : GzDpostSeqAU.shok psegsAUS m1 spk (spz - spk))
      by (apply (GzDpostSeqAU.shok_castA psegsAUS m1 (spz - (spz - spk)) (spz - spk) spk (spz - spk));
          [gzv_lia | reflexivity | exact (conj B1 B2)]).
    assert (SK3 : GzDpostSeqAU.shok psegsAUS m2 spk (spz - spk)).
    { apply (GzDpostSeqAU.shok_agree psegsAUS m1 m2 spk (spz - spk) SK2). intros x Hx.
      destruct (GzDpostSeqAU.shrun_rep spk (spz - spk) x ltac:(gzv_lia) ltac:(gzv_lia) Hx) as (y & Hy & ->).
      apply (C_APRES _ spk _ m1 m2 (shadow_of y) AP2 (GzDpostSeqAU.sh_addrA y ltac:(gzv_lia))).
      - apply C_STKSH; gzv_lia.
      - intros [HX | HX]; [exact (XSH y ltac:(gzv_lia) HX)|].
        rewrite X1 in HX. apply (X_STKSH _ y HX); [gzv_lia | reflexivity]. }
     
    assert (EJ : GzDpostSeqAU.shok psegsAUS m2 (spk - Dk) (spz - (spk - Dk))).
    { apply (GzDpostSeqAU.shok_join psegsAUS m2 (spk - Dk) spk spz); [gzv_lia | gzv_lia | gzv_lia | exact H8 | | exact SK3].
      apply (GzDpostSeqAU.shok_castA psegsAUS m2 (spk - Dk) Dk (spk - Dk) (spk - (spk - Dk)));
        [reflexivity | gzv_lia | exact (conj SZ2 SW2)]. }
    assert (SJ : GzDpostSeqAU.shok psegsAUS m2 (spz - D) D)
      by (apply (GzDpostSeqAU.shok_castA psegsAUS m2 (spk - Dk) (spz - (spk - Dk)) (spz - D) D); [gzv_lia | gzv_lia | exact EJ]).
    destruct SJ as [C1 C2].
    destruct (W_STKSH L RNG' _ _ m2 m' lo spz W2 D C1 C2 AH2 P9 S47 LD MU2 WM2 WO2L) as [E1 E2].
    split; [| exact (conj XP (conj ND IDS))].
    split; [exact FPK|]. split; [exact MI'|].
    split; [exact ST'|].
    split; [exact (W_RAUXV L RNG' _ _ m2 m' lo spz W2 B RX2 AH2 P9 S47 ltac:(gzv_lia) MU2 WM2 WO2L)|].
    split; [exact (W_AHEAP L RNG' _ _ m2 m' lo spz W2 AH2 P9 S47 MU2 WM2 WO2L)|].
    split; [exact LR2|].
    split.
    { apply (A_TRANS _ _ _ m m1 m').
      - apply (W_APRES _ spk spz _ W1 m m1); [gzv_lia | exact BLW | exact MU1 | exact WM1 |].
        apply (GzDpostSeqAU.wfx_apres_okA (GzCallAU.gz_blocksA LB LBL FK) spk spz X (fun a => X a \/ xsysA tp a) W1);
          [intros a Ha; left; exact Ha | exact OK1].
      - apply (A_TRANS _ _ _ m1 m2 m').
        + apply (A_SHIFT (GzCallAU.gz_blocksA LB LBL FK) lo spk spz (fun a => Xk a \/ xsysA tp a)
                   (fun a => X a \/ xsysA tp a) m1 m2); [gzv_lia | gzv_lia | exact BLW | exact AP2 |].
          intros a [Ha | Ha]; [destruct (XS a Ha) as [H | H]; [left; left; exact H | right; exact H] | left; right; exact Ha].
        + apply (W_APRES _ lo spz _ W2 m2 m'); [gzv_lia | exact BLW | exact MU2 | exact WM2 |].
          apply (GzDpostSeqAU.wfx_apres_okA (GzCallAU.gz_blocksA LB LBL' FK) lo spz X (fun a => X a \/ xsysA tp a) W2);
            [intros a Ha; left; exact Ha | exact OK2]. }
    split; [exact (W_SYS L RNG' _ _ m2 m' lo spz W2 _ SC2 AH2 P9 S47 MU2 WM2 WO2L)|].
    split; [exact (W_ERRNO L RNG' _ _ m2 m' lo spz W2 tp _ EC2 AH2 P9 S47 X1 MU2 WM2 WO2L)|].
    split; [exact (W_SCHED L RNG' _ _ m2 m' lo spz W2 d' SR2 AH2 P9 S47 MU2 WM2 WO2L)|].
    split.
    { intros k Hk. destruct (KP2 k Hk) as [H | H]; [left; exact H | right]. intros a Ha.
      destruct (XS a (H a Ha)) as [HX | HX]; [exact HX|]. exfalso.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hk).
      specialize (BLW _ INB). unfold GzCallAU.to_ablockS in BLW. cbn in BLW.
      unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. gzv_lia. }
    split; [exact (W_RT L RNG' _ _ m2 m' lo spz W2 RT2 AH2 P9 S47 MU2 WM2 WO2L)|].
    split; [exact (W_GLOB L RNG' _ _ m2 m' lo spz W2 GL2 AH2 P9 S47 MU2 WM2 WO2L)|].
    exact (conj E1 E2).
  Qed.

   
  

   
  Lemma gzv_callee_postA : forall (T : Z) (L : alayout) (RNG : footprint) (m m1 m2 m3 : mem) (st : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint) (W2 : list (Z * Z)),
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> Frame.wmono psegsAUS m m1 ->
    call_postA GZCOMP_D (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK X lo m1 st' d' m2 LBL' fc' B RNG' ->
    munch W2 m2 m3 -> Frame.wmono psegsAUS m2 m3 ->
    GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL' FK) lo (bv_unsigned sp) X W2 ->
    mem_inv psegsAUS m3 -> stk psegsAUS m3 lo (bv_unsigned sp) ->
    (forall a, bv_unsigned sp - VDEPTH <= a < bv_unsigned sp -> ~ X (shadow_of a)) ->
    call_postA VDEPTH sp tp L RNG LB LBL FK X lo m st' d' m3 LBL' fc' B RNG'.
  Proof.
    intros T L RNG m m1 m2 m3 st d LB LBL FK ra sp tp fc lo B X st' d' LBL' fc' RNG' W2
      Hpre MU1 WM1 Hpost MU3 WM3 OK2 MI3 ST3 HXS.
    destruct DCOMP as [HD0 HD8].
    assert (DC : GZCOMP_D + 80 <= VDEPTH).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteDSAU.GZVACATE_FRAME_AU. gzv_lia. }
    pose proof Hpre as Hp0.
    destruct Hp0 as [(_ & _ & _ & _ & P5 & P6 & _ & _ & P9 & _ & _ & _ & P13 & P14 & _) (X1 & X2 & _ & _ & X5 & _)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & ST & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; gzv_lia).
    set (sk := Z_to_bv 64 (bv_unsigned sp + -80)) in *.
    assert (CHGq : chg (bv_unsigned sp + -80) (bv_unsigned sp) m m1).
    { apply (GzEntryKitAU.gz_chg_of_munchA m m1 (bv_unsigned sp + -80) (bv_unsigned sp) 80);
        [gzv_lia | gzv_lia | exact MU1 | exact WM1]. }
     
    assert (SK : GzDpostSeqAU.shok psegsAUS m (bv_unsigned sp - VDEPTH) VDEPTH) by exact (conj P13 P14).
    assert (SK1 : GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sp - VDEPTH) VDEPTH).
    { apply (GzDpostSeqAU.shok_chgA psegsAUS (bv_unsigned sp + -80) (bv_unsigned sp) m m1 _ _ CHGq);
        [unfold HIGHMEM_LO; gzv_lia | gzv_lia | unfold HIGHMEM_LO; gzv_lia | gzv_lia | gzv_lia | exact SK]. }
    assert (M8 : (bv_unsigned sk - GZCOMP_D) mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; gzv_lia).
    assert (K8 : bv_unsigned sk mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; gzv_lia).
    assert (SHK : GZCOMP_D < VDEPTH - 80 ->
                  GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sk - (VDEPTH - 80)) (VDEPTH - 80 - GZCOMP_D)).
    { intros HLT.
      apply (GzDpostSeqAU.shok_castA psegsAUS m1 (bv_unsigned sp - VDEPTH) (VDEPTH - 80 - GZCOMP_D)); [gzv_lia | reflexivity |].
      exact (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - VDEPTH) VDEPTH (bv_unsigned sp - VDEPTH)
               (VDEPTH - 80 - GZCOMP_D) SK1 ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia)). }
    pose proof (@GzDpostSeqAU.gz_call_post_depthA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                  (VDEPTH - 80) GZCOMP_D sk tp L RNG RNG' LB LBL LBL' FK X lo B m1 m2 st' d' fc'
                  HD0 ltac:(gzv_lia) M8 ltac:(gzv_lia) ltac:(gzv_lia) X1 SHK Hpost (fun a Ha => HXS a ltac:(gzv_lia))) as Hpost2.
    assert (OKW1 : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sk) (bv_unsigned sp) X
                     [(bv_unsigned sp + -80, bv_unsigned sp)])
      by (constructor; [left; cbn [fst snd]; gzv_lia | constructor]).
    exact (gzv_post_seq_loA VDEPTH (VDEPTH - 80) T L RNG m st d LB LBL FK ra sp sk tp fc fc' lo B m1 m2 m3 X X st' d'
             LBL' RNG' [(bv_unsigned sp + -80, bv_unsigned sp)] W2
             Hpre ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia) K8 MU1 WM1 OKW1 Hpost2 MU3 WM3 OK2 MI3 ST3
             (fun a Ha => or_introl Ha) (fun a Ha => HXS a ltac:(gzv_lia))).
  Qed.

   
   
   
  Lemma gzv_comp_headA : forall T L RNG
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B q : Z),
    Tc <= T ->
    bv_unsigned a0 = p -> whandle_cA m d LBL p g -> gz_size g <> 0 ->
    gz_next_in g = GpBuf q -> gz_size g < q + gz_avail_in g ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (GzWriteSAU.gz_comp_zAU RESV g [] 0 d) st
      (fun r st' RNG' ms' => exists (m1 : mem) (jk : list byte) (s0' s1' s2' s3' s4' s5' s6' s7' : word),
         munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 /\ Frame.wmono psegsAUS m m1
         /\ rw_cells psegsAUS m1 (bv_unsigned sp + -80)
              [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
         /\ bv_unsigned s0' = p + 136 /\ bv_unsigned s1' = p + 144 /\ bv_unsigned s3' = p + 48
         /\ bv_unsigned s4' = Z.shiftr (p + 144) 3 + SHB /\ bv_unsigned s5' = Z.shiftr (p + 136) 3 + SHB
         /\ bv_unsigned s7' = Z.shiftr (p + 48) 3 + SHB
         /\ bv_unsigned s2' = p + 40 /\ bv_unsigned s6' = Z.shiftr (p + 40) 3 + SHB
         /\ CPOSTC GZCOMP_D (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
              s0' s1' s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 L LB LBL FK lo B p m1 RNG g d r st' RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_vacate) fc None m (seg_rom psegsAUS)).
  Proof.
    intros T L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B q HT Ha0 HW HSZ HNX NOROOM HLP Hpre.
    destruct DCOMP as [HD0 HD8].
    assert (DC : GZCOMP_D + 80 <= VDEPTH).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.GZVACATE_DEPTH_A,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzWriteDSAU.GZVACATE_FRAME_AU. gzv_lia. }
    pose proof HW as HW0.
    destruct HW0 as (HMODE & HREP & HHAVE & (HWOK & H136) & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hpre as [_ (X1 & X2 & _)].
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    pose proof HREP as HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (ks & Hks & HAs & HNs) & Hc & _ & _ & _ & _ & Hrg & Hrest & _ & _ & _ & BLK).
    assert (KSL : In ks LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | left; reflexivity | exact Hks]).
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ks Hpre KSL) as PPOS.
    rewrite HAs in PPOS.
     
    assert (HBU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ).
    destruct Hrest as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf HBU) as [Hbi _].
    rewrite Hin in Hbi.
    destruct Hbi as ((ki' & Hki' & HAi & HNi) & _ & _ & _ & (_ & AMi)).
    rewrite Hki in Hki'. injection Hki' as <-.
    unfold amem_rng, SHB, HIGHMEM_LO in AMi.
    assert (KIL : In ki LBL).
    { eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | | exact Hki].
      unfold gz_blks. rewrite Hin. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ki Hpre KIL) as IPOS.
    rewrite HAi in IPOS.
    assert (IH0 : 0 < AddrAUS.img_hi) by (vm_compute; reflexivity).
    pose proof HWOK as HWOK0.
    destruct HWOK0 as [[HM0 [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX].
    destruct (S1 HSZ) as (E1 & E2 & HNI & E4 & E5).
    assert (Q0 : 0 <= q).
    { destruct HNI as [(a' & E) | [(A0 & q' & E & Q1) | (q' & E & Q1 & A1 & A2)]]; rewrite HNX in E;
        [discriminate E | injection E as <-; gzv_lia | injection E as <-; gzv_lia]. }
     
    assert (QB : q + gz_avail_in g <= 2 * gz_want g).
    { destruct HNI as [(a' & E) | [(A0 & q' & E & Q1) | (q' & E & Q1 & A1 & A2)]]; rewrite HNX in E;
        [discriminate E | injection E as <-; gzv_lia | injection E as <-; gzv_lia]. }
    unfold gz_ranges in Hrg.
    destruct Hrg as (_ & _ & _ & _ & HSZr & HWNr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAVr & _).
    unfold gz_u32 in HWNr.
    assert (AVB : 0 <= gz_avail_in g < 2 ^ 32) by exact HAVr.
    assert (SZB : 0 <= gz_size g < 2 ^ 32) by exact HSZr.
    destruct (gzv_cellsA m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (C40 & C48 & _ & C144).
    assert (C136' : rw_cells psegsAUS m (p + 136) [C8 (Z_to_bv 64 (ia + q))]) by (rewrite HNX, HAi in C136; exact C136).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (apply Z_to_bv_bv_unsigned).
    apply GzDirectPfSAUK.implMDA_prefixD.
    match goal with |- ExecF.evtF _ _ ?Q _ => set (QQ := Q) end.
    rewrite <- ESP.
    apply (GzipPrintfVacateWalkAU.gzvac_to_comp_walkA RNG QQ ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6 F fc m p (ia + q) (gz_avail_in g) ia (gz_size g) (bv_unsigned sp) lo).
    - gzv_lia.
    - gzv_lia.
    - exact Ha0.
    - gzv_lia.
    - exact AVB.
    - gzv_lia.
    - exact SZB.
    - gzv_lia.
    - gzv_lia.
    - gzv_lia.
    - exact C136'.
    - exact C144.
    - exact C48.
    - exact C40.
    - exact BLK.
    - exact FPA.
    - exact SB.
    - exact FIMG.
    - exact ST.
    - exact LOA.
    - gzv_lia.
    - exact SPH.
    - eapply ExecF.rng_sub; [exact FSTK | gzv_lia | gzv_lia].
    - gzv_lia.
    - exact MI.
    - intros a1' a2' a3' a4' s0' s1' s2' s3' s4' s5' s6' s7' m1 jk1 Ea1 Ea2 Ea3 Ea4 Es0 Es1 Es2 Es3 Es4 Es5 Es6 Es7
        MU1 WM1 MI1 ST1 FR1 C136m C144m C48m C40m.
      apply ExecF.evtF_done. unfold QQ. cbv beta.
      assert (CHG : chg lo (bv_unsigned sp) m m1)
        by (apply (GzEntryKitAU.gz_chg_of_munchA m m1 lo (bv_unsigned sp) 80); [gzv_lia | gzv_lia | exact MU1 | exact WM1]).
      assert (CHGq : chg (bv_unsigned sp + -80) (bv_unsigned sp) m m1)
        by (apply (GzEntryKitAU.gz_chg_of_munchA m m1 (bv_unsigned sp + -80) (bv_unsigned sp) 80);
            [gzv_lia | gzv_lia | exact MU1 | exact WM1]).
       
      assert (REP1 : repA m1 (Lof d LBL) p g).
      { destruct CHG as (WM0 & EQ).
        exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m1 _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH HREP
                 (GzEntryKitAU.gz_in_heap_appA _ g LB LBL HIH) HB LOA WM0 EQ). }
      assert (WIc1 : GzCallAU.gz_whinv_cA psegsAUS m1 (Lof d LBL) p g).
      { split; [exact HWOK|]. intros _. exists bi, si, ki. split; [exact Hin|]. split; [exact Hki|].
        rewrite HNX, HAi. exact C136m. }
      assert (HW1 : whandle_cA m1 d LBL p g) by exact (conj HMODE (conj REP1 (conj HHAVE (conj WIc1 HIH)))).
       
      assert (LP1 : GzipRuntimePinAU.pin psegsAUS LOCPS m1 tp).
      { rewrite X1 in HLP |- *. exact (pinned_stack m m1 lo (bv_unsigned sp) HLP LOA CHG). }
       
      assert (Hpre1 : call_preA GZCOMP_D Tc L RNG m1 st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0))
                        (Z_to_bv 64 (bv_unsigned sp + -80)) tp fc lo B).
      { assert (M16 : (bv_unsigned sp - (bv_unsigned sp + -80)) mod 16 = 0)
          by (replace (bv_unsigned sp - (bv_unsigned sp + -80)) with 80 by gzv_lia; reflexivity).
        exact (@GzDpostSeqAU.gz_call_pre_pushA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                 sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                 HPF L1 P_SYS P_ERRNO
                 VDEPTH T GZCOMP_D Tc L RNG m m1 st d LB LBL FK ra (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) sp tp fc
                 (bv_unsigned sp + -80) lo B
                 Hpre HD0 ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia) M16 HT ltac:(vm_compute; reflexivity) CHGq MI1 ST1). }
      assert (BS1 : bv_signed a1' = 0) by (apply gzv_word_eq in Ea1; subst a1'; vm_compute; reflexivity).
      eapply GzDirectPfSAUK.implMDA_monoD.
      + exact (HCOMP (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                 s0' s1' (Z_to_bv 64 p) a1' a2' a3' a4' (Z_to_bv 64 0) a6 a7 s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6 F fc
                 m1 L RNG st d LB LBL FK p g 0 [] lo B
                 ltac:(apply unsigned_lit; gzv_lia) BS1 ltac:(gzv_lia) HW1
                 ltac:(intros a' E; rewrite HNX in E; discriminate E)
                 ltac:(intros _; reflexivity)
                 ltac:(intros E; contradiction)
                 ltac:(intros a at_ptr; rewrite HNX in at_ptr; discriminate)
                 LP1 Hpre1).
      + intros r st' RNG' ms' HQ. exists m1, jk1, s0', s1', s2', s3', s4', s5', s6', s7'.
        split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
        split; [exact Es0|]. split; [exact Es1|]. split; [exact Es3|].
        split; [exact Es4|]. split; [exact Es5|]. split; [exact Es7|].
        split; [exact Es2|]. split; [exact Es6 | exact HQ].
  Qed.

   
   
   
  Lemma gzv_comp0_tailA : forall T L RNG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B q : Z)
      (r : Z) (g1 : gzst) (e : list Z) (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state)
      (m1 : mem) (jk : list byte) (s0' s1' s2' s3' s4' s5' s6' s7' : word),
    whandle_cA m d LBL p g -> gz_size g <> 0 -> gz_next_in g = GpBuf q ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> Frame.wmono psegsAUS m m1 ->
    rw_cells psegsAUS m1 (bv_unsigned sp + -80) [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    bv_unsigned s0' = p + 136 -> bv_unsigned s1' = p + 144 -> bv_unsigned s3' = p + 48 ->
    bv_unsigned s4' = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5' = Z.shiftr (p + 136) 3 + SHB ->
    bv_unsigned s7' = Z.shiftr (p + 48) 3 + SHB ->
    CPOSTC GZCOMP_D (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
      s0' s1' s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 L LB LBL FK lo B p m1 RNG g d ((r, g1, e), d1) st1 RNG1 ms1 ->
    gz_avail_in g1 = 0 ->
    ExecF.evtF psegsAUS RNG1
      (VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d (vacA_tail (r, g1, e), d1)
         st1 RNG1) ms1.
  Proof.
    intros T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo B q r g1 e d1 st1 RNG1
      ms1 m1 jk s0' s1' s2' s3' s4' s5' s6' s7' HW HSZ HNX Hpre MU1 WM1 FR Es0 Es1 Es3 Es4 Es5 Es7 HQ A1.
    pose proof HW as HW0.
    destruct HW0 as (HMODE & HREP & HHAVE & (HWOK & H136) & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    pose proof HREP as HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk0 & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (ks & Hks & HAs & HNs) & Hc & _ & _ & _ & _ & Hrg & Hrest & _ & _ & _ & BLK).
    assert (KSL : In ks LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | left; reflexivity | exact Hks]).
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ks Hpre KSL) as PPOS.
    rewrite HAs in PPOS.
    assert (HBU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ).
    destruct Hrest as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf HBU) as [Hbi _].
    rewrite Hin in Hbi.
    destruct Hbi as ((ki' & Hki' & HAi & HNi) & _ & _ & _ & (_ & AMi)).
    rewrite Hki in Hki'. injection Hki' as <-.
    unfold amem_rng, SHB, HIGHMEM_LO in AMi.
    assert (KIL : In ki LBL).
    { eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | | exact Hki].
      unfold gz_blks. rewrite Hin. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ki Hpre KIL) as IPOS.
    rewrite HAi in IPOS.
    assert (IH0 : 0 < AddrAUS.img_hi) by (vm_compute; reflexivity).
    unfold gz_ranges in Hrg.
    destruct Hrg as (_ & _ & _ & _ & HSZr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAVr & _).
    assert (AVB : 0 <= gz_avail_in g < 2 ^ 32) by exact HAVr.
    assert (SZB : 0 <= gz_size g < 2 ^ 32) by exact HSZr.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; gzv_lia).
     
    unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU in HQ. cbv beta iota in HQ.
    destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL'
                    & Ems & CP & HBK & HLK & HWH1 & HBUF1 & _ & _ & _ & _).
    subst ms1.
    pose proof HWH1 as (HMODE1 & HREP1 & HHAVE1 & (HWOK1 & H1361) & HIH1).
    destruct HBUF1 as (KIN & KOUT).
    destruct (KIN bi si Hin) as (si1 & Hin1 & HLbi).
    assert (HSZ1 : gz_size g1 <> 0).
    { intros E. pose proof HWOK1 as ((_ & _ & _ & _ & _ & _ & _ & _ & S0' & _) & _). destruct (S0' E) as (E2 & _).
      rewrite Hin1 in E2. discriminate E2. }
    pose proof HREP1 as HREP1c.
    destruct HREP1c as (pa1 & ma1 & ia1 & oa1 & nx1 & st1' & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & p11 & p21
                        & z11 & z21 & Hself1 & Hc1 & LQ1 & LQ2 & LQ3 & LQ4 & Hrg1 & Hrest1 & Hbf1 & Hmd1 & Hap1 & BLK1).
    pose proof Hrest1 as Hrest1c.
    destruct Hrest1c as (_ & _ & _ & _ & Hbuf1 & _).
    assert (HBU1 : GzStateP.gz_bufs g1 = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ1).
    destruct (Hbuf1 HBU1) as [Hbi1 _].
    rewrite Hin1 in Hbi1.
    destruct Hbi1 as ((ki1 & Hki1 & HAi1 & HNi1) & _).
    rewrite HLbi, Hki in Hki1. injection Hki1 as <-.
    rewrite HAi in HAi1. subst ia1.
     
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    rewrite USK in Q3.
     
    destruct (gzv_cellsA m2 p g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21 Hc1)
      as (D40 & D48 & D136 & D144).
    rewrite A1 in D144.
    assert (D136' : rw_cells psegsAUS m2 (p + 136) [C8 (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 ni1)))]).
    { rewrite Z_to_bv_bv_unsigned. rewrite A1 in D136. exact D136. }
     
    destruct Hself1 as (k1 & Hk1 & Hka1 & Hks1).
    assert (Hin' : In k1 (LB ++ LBL')) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk1)).
    assert (INB' : In (GzCallAU.to_ablockS k1) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin').
    assert (HBk : 0 <= LibBlkMapA.ab3_addr k1 /\ 0 <= LibBlkMapA.ab3_size k1
                  /\ LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INB').
    destruct HBk as (KB0 & KBS & KB1).
    destruct (L4 _ _ _ _ _ k1 Q5 INB') as (R1 & R2).
    rewrite Hka1 in R1, R2, KB0, KB1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k1))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by gzv_lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. gzv_lia. }
    apply (fun H => ExecF.rng_sub RNG1 p (LibBlkMapA.ab3_size k1) p 248 H (Z.le_refl p) ltac:(gzv_lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG1 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k1))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(gzv_lia)) in R2.
     
    assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
    { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
        [now vm_compute | now vm_compute | exact LOA | exact Q1 | exact P15]. }
    destruct FP1 as (G1 & _ & G3 & _).
     
    assert (FRK : forall a, bv_unsigned sp + -80 <= a < bv_unsigned sp + -80 + Z.of_nat (cells_size
                    [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) ->
                  m2 (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m2 (wa a) <> None)).
    { intros a Ha. cbn [cells_size csize] in Ha.
      apply (@GzDpostSeqAU.gz_call_post_stk_sameA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE
               GZCOMP_D (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG RNG1 LB LBL LBL' FK _ lo B m1 m2 st1 d1 fc' a CP);
        [rewrite USK; gzv_lia | gzv_lia | |].
      - intros XA. unfold GzStateBlkA.gzfpA in XA.
        destruct XA as [XA | (b & kb & Hb & _ & Hkb & XA)]; [gzv_lia|].
        destruct (HB kb ltac:(apply in_or_app; right; exact (GzLeafStateAU.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb)))
          as (_ & _ & KB). gzv_lia.
      - intros XS. rewrite X1 in XS. pose proof (X_BELOW a XS). gzv_lia. }
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp + -80)
                    [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m1 m2 _ _ FR).
      - intros a Ha. exact (proj2 (FRK a Ha)).
      - intros a Ha. exact (proj1 (FRK a Ha)). }
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (apply Z_to_bv_bv_unsigned).
    set (g' := gz_set_next_in (GpBuf 0) g1).
    assert (ET : vacA_tail (r, g1, e) = (0, g')).
    { unfold vacA_tail, g'. cbv beta iota zeta. rewrite A1. reflexivity. }
    rewrite ET.
    match goal with |- ExecF.evtF _ _ ?Q _ => set (QQ := Q) end.
    eapply (GzipPrintfVacateWalkAU.gzvac_after_comp0_walkA RNG1 QQ (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) gp tp t0' t1' t2'
              s0' s1' (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3' t4' t5' t6'
              s0 s1 s2 s3 s4 s5 s6 s7 ra jk F' fc' m2 p (bv_unsigned (Z_to_bv 64 ni1)) ia (bv_unsigned sp) lo).
    - gzv_lia.
    - gzv_lia.
    - apply bv_unsigned_in_range.
    - gzv_lia.
    - exact Es0.
    - exact Es1.
    - exact Es3.
    - exact Es4.
    - exact Es5.
    - exact Es7.
    - exact D136'.
    - exact D144.
    - exact D48.
    - exact BLK1.
    - exact (conj R1 R2).
    - exact Q3.
    - exact LOA.
    - gzv_lia.
    - exact SPH.
    - eapply ExecF.rng_sub; [exact G1 | gzv_lia | gzv_lia].
    - exact FR2.
    - exact SEP.
    - exact Q2.
    - intros sp' a0' a1' a2' m3 Esp Ea0 MU3 WM3 MI3 ST3 C136m C144m C48m.
      apply ExecF.evtF_done. unfold QQ.
      apply gzv_word_eq in Esp. rewrite ESP in Esp. subst sp'.
      apply gzv_word_eq in Ea0. subst a0'.
       
      assert (SB1 : GzStateRebuildP.gz_same_blocks g1 g')
        by exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl
                    (or_introl eq_refl))))))).
      assert (EL1 : gz_in_live g1 = (0, 0)) by (unfold gz_in_live; rewrite A1; destruct (gz_next_in g1); reflexivity).
      assert (EL' : gz_in_live g' = (0, 0)).
      { change (gz_in_live g') with (if gz_avail_in g1 =? 0 then (0, 0) else (0, 0 + gz_avail_in g1)).
        rewrite A1. reflexivity. }
      assert (REST' : GzLeafStateAU.gzrestA gz_defrep gz_infrep m2 (Lof d1 LBL') p g' pa1 ma1 ia oa1).
      { destruct Hrest1 as (R1' & R2' & R3' & R4' & R5' & R6').
        split; [exact R1'|]. split; [exact R2'|]. split; [exact R3'|]. split; [exact R4'|]. split; [| exact R6'].
        intros HB2. destruct (R5' HB2) as [Ri Ro]. split; [| exact Ro].
        rewrite EL'. rewrite EL1 in Ri. exact Ri. }
      assert (SHK : forall a, 0 <= a < 2 ^ 47 -> m3 (wa (shadow_of a)) = m2 (wa (shadow_of a))).
      { intros a Ha. pose proof (A_OFFSH L RNG1 _ _ m2 k1 a Q5 INB' Ha) as NS. rewrite Hka1 in NS.
        pose proof (GzDpostSeqAU.sh_addrA a Ha) as SA.
        apply MU3. cbn [outside]. rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia. }
      assert (FB : forall a, p <= a < p + 248
                             \/ GzStateBlkA.gz_blks_fpA (Lof d1 LBL') (GzStateBlkA.gz_ownedA g1) a -> 0 <= a < ATOP).
      { intros a [H | (b & kb & Hb & Hkb & Hr)]; [gzv_lia|].
        assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
          by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
              exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
        assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                      /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
        gzv_lia. }
      assert (KEEP : GzLeafRebuildAU.gz_stw_keepA (Lof d1 LBL') p g1 m2 m3).
      { unfold GzLeafRebuildAU.gz_stw_keepA. split; [| split].
        - intros a Ha NW. pose proof (FB a Ha) as RA. unfold GzStateP.gz_state_w in NW.
          apply MU3. cbn [outside]. rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia.
        - intros a Ha. pose proof (FB a Ha) as RA. apply SHK. gzv_lia.
        - intros b kb Hb Hkb.
          assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
            by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
          assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                        /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
          apply SHK. gzv_lia. }
      assert (CELLS : rw_cells psegsAUS m3 p
                        (GzStateP.gz_cells g' pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia no1 ao1 p11 p21 z11 z21)).
      { replace (GzStateP.gz_cells g' pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia no1 ao1 p11 p21 z11 z21)
          with (GzStateP.gz_cells g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ia no1 ao1 p11 p21 z11 z21)
          by (unfold GzStateP.gz_cells; change (gz_avail_in g') with (gz_avail_in g1); rewrite A1; reflexivity).
        exact (gzv_cells_set136A m2 m3 p g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21 ia
                 Hc1 A1 MU3 WM3 C136m). }
      assert (REP3 : repA m3 (Lof d1 LBL') p g').
      { exact (GzLeafRebuildAU.gzrepA_rebuild gz_defrep gz_infrep m2 m3 (Lof d1 LBL') p g1 g' pa1 ma1 ia oa1 nx1 st1'
                 jk1 hw1 ef1 rs1 fn1 ia no1 ao1 p11 p21 z11 z21 FDH FIH HREP1 SB1 REST' Hrg1 Hbf1 Hmd1 LQ1 LQ2 LQ3 LQ4
                 WM3 KEEP CELLS). }
      assert (WIc3 : GzCallAU.gz_whinv_cA psegsAUS m3 (Lof d1 LBL') p g').
      { split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_avail0 g1 HWOK1 A1)|].
        intros _. exists bi, si1, ki.
        split; [exact Hin1|]. split; [rewrite HLbi; exact Hki|].
        change (rw_cells psegsAUS m3 (p + 136) [C8 (Z_to_bv 64 (LibBlkMapA.ab3_addr ki + 0))]).
        rewrite Z.add_0_r, HAi. exact C136m. }
      assert (WI3 : GzCallAU.gz_whinvA psegsAUS m3 (Lof d1 LBL') p g').
      { split; [| exact (proj2 WIc3)].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_strict; [exact (proj1 WIc3)|].
        intros _. split.
        - intros a' E. change (gz_next_in g') with (GpBuf 0) in E. discriminate E.
        - intros q' _ Hpos. change (gz_avail_in g') with (gz_avail_in g1) in Hpos. gzv_lia. }
       
      assert (OKW2 : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL' FK) lo (bv_unsigned sp)
                       (GzStateBlkA.gzfpA (Lof d LBL) p g) [(p + 136, p + 144)]).
      { constructor; [| constructor]. right. split.
        - exists k1. split; [exact INB'|]. cbn [fst snd]. rewrite Hka1. gzv_lia.
        - intros a Ha. cbn [fst snd] in Ha. unfold GzStateBlkA.gzfpA. left. gzv_lia. }
      assert (HXS : forall a, bv_unsigned sp - VDEPTH <= a < bv_unsigned sp ->
                      ~ GzStateBlkA.gzfpA (Lof d LBL) p g (shadow_of a)).
      { intros a Ha XA. unfold GzStateBlkA.gzfpA in XA.
        destruct XA as [XA | (b & kb & Hb & _ & Hkb & XA)].
        - apply (A_OFFSH L RNG _ _ m ks a P1 (gzv_in_blocksA LB LBL FK ks KSL) ltac:(gzv_lia)). rewrite HAs. gzv_lia.
        - assert (INb : In kb LBL) by exact (GzLeafStateAU.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb).
          exact (A_OFFSH L RNG _ _ m kb a P1 (gzv_in_blocksA LB LBL FK kb INb) ltac:(gzv_lia) XA). }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_postA. cbv beta iota.
      unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
      exists t0', t1', t2', a1', a2', b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m3, LBL'.
      split; [reflexivity|].
      split.
      { exact (gzv_callee_postA T L RNG m m1 m2 m3 st d LB LBL FK ra sp tp fc lo B _ st1 d1 LBL' fc' RNG1
                 [(p + 136, p + 144)] Hpre MU1 WM1 CP MU3 WM3 OKW2 MI3 ST3 HXS). }
      split; [exact HBK|]. split; [exact HLK|].
      split; [exact (conj HMODE1 (conj REP3 (conj HHAVE1 (conj WIc3 HIH1))))|].
      split; [exact (conj KIN KOUT)|].
      split; [change (gz_avail_in g') with (gz_avail_in g1); gzv_lia|].
      split; [intros _; exact (conj HMODE1 (conj REP3 (conj HHAVE1 (conj WI3 HIH1))))|].
      intros Hz. exfalso. exact (Hz eq_refl).
  Qed.


   
  

   
  Hypothesis W_WIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  Hypothesis BLK_EQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis RTC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.GZA_RT_CELLS rt_cellsS.

   
  

   
  Local Lemma gzv_cells_set136nA : forall (m m2 : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      (o : option (N * list Z)),
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gz_avail_in g <> 0 ->
    munch [(p + 136, p + 144)] m m2 -> Frame.wmono psegsAUS m m2 ->
    rw_cells psegsAUS m2 (p + 136) [C8 (Z_to_bv 64 ia)] ->
    rw_cells psegsAUS m2 p (GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_in o g)) pa ma ia oa nx st jk hw ef rs
                             fn ni no ao pad1 pad2 zr1 zr2).
  Proof.
    intros m m2 p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 o Hc A0 MU WM K.
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    assert (AG : forall i j,
              (forall a, p + Z.of_nat (cells_size (firstn i cs)) <= a
                         < p + Z.of_nat (cells_size (firstn i cs)) + Z.of_nat (cells_size (firstn j (skipn i cs))) ->
                         0 <= a < 2 ^ 64 /\ ~ (p + 136 <= a < p + 144)) ->
              rw_cells psegsAUS m2 (p + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
    { intros i j HA.
      apply (GzStateP.rw_cells_agree psegsAUS m m2 _ _ (GzqRepCellsP.rw_cells_slice psegsAUS m p cs i j Hc) WM).
      intros a Ha. destruct (HA a Ha) as (R & N1). apply MU. cbn [outside].
      rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia. }
    assert (S0 : rw_cells psegsAUS m2 (p + 0) (firstn 26 cs)).
    { refine (AG 0%nat 26%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    assert (S27 : rw_cells psegsAUS m2 (p + 144) (skipn 27 cs)).
    { refine (AG 27%nat 40%nat _). intros a Ha. unfold cs in Ha. gzv_sz. }
    rewrite Z.add_0_r in S0.
    set (cs' := GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_in o g)) pa ma ia oa nx st jk hw ef rs fn ni no ao
                  pad1 pad2 zr1 zr2).
    assert (K' : rw_cells psegsAUS m2 (p + 136) (firstn 1 (skipn 26 cs'))).
    { change (rw_cells psegsAUS m2 (p + 136) [C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else ia + 0))]).
      rewrite (proj2 (Z.eqb_neq _ _) A0), Z.add_0_r. exact K. }
    change cs' with (firstn 26 cs' ++ (firstn 1 (skipn 26 cs') ++ skipn 27 cs')).
    apply (GzDirectPfSAUK.rw_cells_app_atD m2 p _ _ (p + 136)); [exact S0 | | unfold cs'; gzv_sz].
    apply (GzDirectPfSAUK.rw_cells_app_atD m2 (p + 136) _ _ (p + 144)); [exact K' | exact S27 | unfold cs'; gzv_sz].
  Qed.

   
  

   
  Local Lemma gzv_rest_newinA : forall (m m' : mem) L p g pa ma ia oa b (s s' : list Z) (z : gzptr),
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> GzStateBlkA.gz_apartA L g p ->
    Frame.wmono psegsAUS m m' -> gz_in g = Some (b, s) ->
    GzLeafRebuildAU.gz_stw_keepA L p (gz_set_in None g) m m' ->
    GzLeafStateAU.buf_okA m' L (Some (b, s')) ia (fst (gz_in_live (gz_set_next_in z (gz_set_in (Some (b, s')) g))))
      (snd (gz_in_live (gz_set_next_in z (gz_set_in (Some (b, s')) g)))) ->
    GzLeafStateAU.gzrestA gz_defrep gz_infrep m' L p (gz_set_next_in z (gz_set_in (Some (b, s')) g)) pa ma ia oa.
  Proof.
    intros m m' L p g pa ma ia oa b s s' z (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs) Hap WM Hin KP HNEW.
    assert (OS : forall b0, In b0 (GzStateBlkA.gz_ownedA (gz_set_in None g)) -> In b0 (GzStateBlkA.gz_ownedA g)).
    { intros b0 Hb0.
      change (GzStateBlkA.gz_ownedA (gz_set_in None g))
        with (gz_path_blk g :: (match gz_out g with Some (b1, _) => [b1] | None => [] end
                                ++ match gz_msg g with GzMsg b1 _ => [b1] | GzNoMsg => [] end
                                ++ gz_strm_blks (gz_strm g))) in Hb0.
      unfold GzStateBlkA.gz_ownedA, gz_blks. rewrite Hin. cbn [tl app].
      destruct Hb0 as [E | H]; [left; exact E | right; right; exact H]. }
    assert (AP0 : GzStateBlkA.gz_apartA L (gz_set_in None g) p)
      by (intros b0 k Hb Hk; exact (Hap b0 k (OS b0 Hb) Hk)).
    assert (R0 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m L p (gz_set_in None g) pa ma ia oa).
    { split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. split; [exact I | exact (proj2 (Hbuf HB))]. }
    destruct (GzLeafRebuildAU.gzrestA_munch_fp gz_defrep gz_infrep m m' L p (gz_set_in None g) pa ma ia oa FDH FIH R0 AP0
                WM KP) as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [| exact R6].
    intros HB. split; [exact HNEW | exact (proj2 (R5 HB))].
  Qed.

   
  

   
  Lemma gzv_comp1_tailA : forall T L RNG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (lo B q : Z)
      (r : Z) (g1 : gzst) (e : list Z) (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (ms1 : machine_state)
      (m1 : mem) (jk : list byte) (s0' s1' s2' s3' s4' s5' s6' s7' : word),
    whandle_cA m d LBL p g -> gz_size g <> 0 -> gz_next_in g = GpBuf q ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch [(bv_unsigned sp + -80, bv_unsigned sp)] m m1 -> Frame.wmono psegsAUS m m1 ->
    rw_cells psegsAUS m1 (bv_unsigned sp + -80) [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    bv_unsigned s0' = p + 136 -> bv_unsigned s1' = p + 144 -> bv_unsigned s3' = p + 48 ->
    bv_unsigned s4' = Z.shiftr (p + 144) 3 + SHB -> bv_unsigned s5' = Z.shiftr (p + 136) 3 + SHB ->
    bv_unsigned s7' = Z.shiftr (p + 48) 3 + SHB ->
    bv_unsigned s2' = p + 40 -> bv_unsigned s6' = Z.shiftr (p + 40) 3 + SHB ->
    CPOSTC GZCOMP_D (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp
      s0' s1' s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 L LB LBL FK lo B p m1 RNG g d ((r, g1, e), d1) st1 RNG1 ms1 ->
    gz_avail_in g1 <> 0 ->
    ExecF.evtF psegsAUS RNG1
      (VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d (vacA_tail (r, g1, e), d1)
         st1 RNG1) ms1.
  Proof.
    intros T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo B q r g1 e d1 st1 RNG1
      ms1 m1 jk s0' s1' s2' s3' s4' s5' s6' s7' HW HSZ HNX Hpre MU1 WM1 FR Es0 Es1 Es3 Es4 Es5 Es7 Es2 Es6 HQ A1.
    pose proof HW as HW0.
    destruct HW0 as (HMODE & HREP & HHAVE & (HWOK & H136) & HIH).
    destruct (gzv_entryA T L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre HREP HIH)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (gzv_sp47A T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre) as SPH.
    pose proof gzv_depth_geA as DG.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStackDepthsSA.AMEMMOVE_STACK_SA in DG.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    pose proof HREP as HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk0 & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (ks & Hks & HAs & HNs) & Hc & _ & _ & _ & _ & Hrg & Hrest & _ & _ & HapG & BLK).
    assert (KSL : In ks LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | left; reflexivity | exact Hks]).
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ks Hpre KSL) as PPOS.
    rewrite HAs in PPOS.
    assert (HBU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ).
    destruct Hrest as (_ & _ & _ & _ & Hbuf & _).
    destruct (Hbuf HBU) as [Hbi _].
    rewrite Hin in Hbi.
    destruct Hbi as ((ki' & Hki' & HAi & HNi) & _ & _ & _ & (_ & AMi)).
    rewrite Hki in Hki'. injection Hki' as <-.
    unfold amem_rng, SHB, HIGHMEM_LO in AMi.
    assert (KIL : In ki LBL).
    { eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH | | exact Hki].
      unfold gz_blks. rewrite Hin. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
    pose proof (gzv_posA T L RNG m st d LB LBL FK ra sp tp fc lo B ki Hpre KIL) as IPOS.
    rewrite HAi in IPOS.
    assert (IH0 : 0 < AddrAUS.img_hi) by (vm_compute; reflexivity).
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; gzv_lia).
    assert (ESP : Z_to_bv 64 (bv_unsigned sp) = sp) by (apply Z_to_bv_bv_unsigned).
     
    assert (HBS : bi <> gz_self g).
    { intros E. pose proof (HapG bi ki (GzStateP.in_owned_in g bi si Hin) Hki) as HAP.
      rewrite E, Hks in Hki. injection Hki as <-. gzv_lia. }
     
    unfold GzWriteSAU.gz_c_post_cAU, GzWriteSAU.gz_w_postAU in HQ. cbv beta iota in HQ.
    destruct HQ as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL'
                    & Ems & CP & HBK & HLK & HWH1 & HBUF1 & _ & HAV1 & HNXB & _).
    subst ms1.
    pose proof HWH1 as (HMODE1 & HREP1 & HHAVE1 & (HWOK1 & H1361) & HIH1).
    destruct HBUF1 as (KIN & KOUT).
    destruct (KIN bi si Hin) as (si1 & Hin1 & HLbi).
    assert (HSZ1 : gz_size g1 <> 0).
    { intros E. pose proof HWOK1 as ((_ & _ & _ & _ & _ & _ & _ & _ & S0' & _) & _). destruct (S0' E) as (E2 & _).
      rewrite Hin1 in E2. discriminate E2. }
    destruct (HNXB q HNX HSZ) as (q1 & HNX1).
     
    pose proof HWOK1 as [[_ [_ [W2w [_ [_ [_ [_ [_ [_ S1w]]]]]]]]] _].
    destruct (S1w HSZ1) as (E1w & (b0 & bs0 & Hin0 & Hl0 & Hbl0) & HNIw & _ & _).
    rewrite Hin1 in Hin0. injection Hin0 as <- <-.
    assert (QB1 : 0 <= q1 /\ q1 + gz_avail_in g1 <= 2 * gz_want g1).
    { destruct HNIw as [(a' & E) | [(A0 & q' & E & Q') | (q' & E & Q' & AP & A2)]]; rewrite HNX1 in E;
        [discriminate E | injection E as <-; gzv_lia | injection E as <-; gzv_lia]. }
    destruct QB1 as (QL0 & QLA).
    unfold GzWrite_m.zlen in Hl0.
     
    pose proof HREP1 as HREP1c.
    destruct HREP1c as (pa1 & ma1 & ia1 & oa1 & nx1 & st1' & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & p11 & p21
                        & z11 & z21 & Hself1 & Hc1 & LQ1 & LQ2 & LQ3 & LQ4 & Hrg1 & Hrest1 & Hbf1 & Hmd1 & Hap1 & BLK1).
    pose proof Hrg1 as Hrg1c. unfold gz_ranges in Hrg1c.
    destruct Hrg1c as (_ & _ & _ & _ & HSZr1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAVr1 & _).
    assert (AVR1 : 0 <= gz_avail_in g1 < 2 ^ 32) by exact HAVr1.
    assert (AVB1 : 0 < gz_avail_in g1 < 2 ^ 31) by gzv_lia.
    assert (SZB1 : 0 <= gz_size g1 < 2 ^ 31) by gzv_lia.
    pose proof Hrest1 as Hrest1c.
    destruct Hrest1c as (_ & _ & _ & _ & Hbuf1 & _).
    assert (HBU1 : GzStateP.gz_bufs g1 = true) by (unfold GzStateP.gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ1).
    destruct (Hbuf1 HBU1) as [Hbi1 _].
    assert (EL1 : gz_in_live g1 = (q1, q1 + gz_avail_in g1)).
    { unfold gz_in_live. rewrite HNX1. rewrite (proj2 (Z.eqb_neq _ _) A1). reflexivity. }
    rewrite EL1, Hin1 in Hbi1. cbn [fst snd] in Hbi1.
    destruct Hbi1 as ((ki1 & Hki1 & HAi1 & HNi1) & HLH1 & HHI1 & (j1 & j2 & HCB1) & (SHZ1 & AMI1)).
    rewrite HLbi, Hki in Hki1. injection Hki1 as <-.
    rewrite HAi in HAi1. subst ia1.
    assert (HKI' : Lof d1 LBL' bi = Some ki) by (rewrite HLbi; exact Hki).
    pose proof (Hap1 bi ki (GzStateP.in_owned_in g1 bi si1 Hin1) HKI') as APi.
    rewrite HAi in APi.
     
    pose proof CP as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & XP & ND & IDS).
    rewrite USK in Q3.
     
    destruct (gzv_cellsA m2 p g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21 Hc1)
      as (D40 & D48 & D136 & D144).
    assert (D136' : rw_cells psegsAUS m2 (p + 136) [C8 (Z_to_bv 64 (ia + q1))]).
    { rewrite (proj2 (Z.eqb_neq _ _) A1), HNX1 in D136. exact D136. }
     
    destruct Hself1 as (k1 & Hk1 & Hka1 & Hks1).
    assert (Hin' : In k1 (LB ++ LBL')) by (apply in_or_app; right; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk1)).
    assert (INB' : In (GzCallAU.to_ablockS k1) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin').
    assert (HBk : 0 <= LibBlkMapA.ab3_addr k1 /\ 0 <= LibBlkMapA.ab3_size k1
                  /\ LibBlkMapA.ab3_addr k1 + LibBlkMapA.ab3_size k1 <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INB').
    destruct HBk as (KB0 & KBS & KB1).
    destruct (L4 _ _ _ _ _ k1 Q5 INB') as (R1 & R2).
    rewrite Hka1 in R1, R2, KB0, KB1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k1))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by gzv_lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. gzv_lia. }
    apply (fun H => ExecF.rng_sub RNG1 p (LibBlkMapA.ab3_size k1) p 248 H (Z.le_refl p) ltac:(gzv_lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG1 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k1))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(gzv_lia)) in R2.
     
    assert (FP1 : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG1 lo).
    { apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo);
        [now vm_compute | now vm_compute | exact LOA | exact Q1 | exact P15]. }
    destruct FP1 as (G1 & _ & G3 & _).
     
    assert (FRK : forall a, bv_unsigned sp + -80 <= a < bv_unsigned sp + -80 + Z.of_nat (cells_size
                    [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) ->
                  m2 (wa a) = m1 (wa a) /\ (wview psegsAUS m1 (wa a) <> None -> wview psegsAUS m2 (wa a) <> None)).
    { intros a Ha. cbn [cells_size csize] in Ha.
      apply (@GzDpostSeqAU.gz_call_post_stk_sameA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE
               GZCOMP_D (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG RNG1 LB LBL LBL' FK _ lo B m1 m2 st1 d1 fc' a CP);
        [rewrite USK; gzv_lia | gzv_lia | |].
      - intros XA. unfold GzStateBlkA.gzfpA in XA.
        destruct XA as [XA | (b & kb & Hb & _ & Hkb & XA)]; [gzv_lia|].
        destruct (HB kb ltac:(apply in_or_app; right; exact (GzLeafStateAU.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb)))
          as (_ & _ & KB). gzv_lia.
      - intros XS. rewrite X1 in XS. pose proof (X_BELOW a XS). gzv_lia. }
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp + -80)
                    [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m1 m2 _ _ FR).
      - intros a Ha. exact (proj2 (FRK a Ha)).
      - intros a Ha. exact (proj1 (FRK a Ha)). }
     
    assert (KIL1 : In ki LBL').
    { eapply GzLeafStateAU.gz_in_heapA_blk; [exact HIH1 | | exact HKI'].
      unfold gz_blks. rewrite Hin1. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
    assert (INBi : In (GzCallAU.to_ablockS ki) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact KIL1).
    assert (HBi : 0 <= LibBlkMapA.ab3_addr ki /\ 0 <= LibBlkMapA.ab3_size ki
                  /\ LibBlkMapA.ab3_addr ki + LibBlkMapA.ab3_size ki <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INBi).
    destruct HBi as (IB0 & IBS & IB1).
    destruct (L4 _ _ _ _ _ ki Q5 INBi) as (RI1 & _).
    rewrite HAi in IB0, IB1, RI1.
     
    destruct (W_WIN L RNG1 _ _ m2 ki (ia + q1) (gz_avail_in g1) Q5 INBi ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia))
      as ((AMS & NSZ & WS) & WSS).
    destruct (W_WIN L RNG1 _ _ m2 ki ia (gz_avail_in g1) Q5 INBi ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia))
      as ((AMD & _ & WD) & WSD).
    

     
    assert (UPB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned m2 ia (ia + Z.of_nat (length si1))).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_unpoisoned_of_shz m2 ia
               (Z.of_nat (length si1)));
        [gzv_lia | gzv_lia | unfold amem_rng, SHB, HIGHMEM_LO in AMI1; gzv_lia | exact SHZ1]. }
    assert (USRC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned m2 (ia + q1) (ia + q1 + gz_avail_in g1))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_sub m2 ia (ia + Z.of_nat (length si1)));
          [exact UPB | gzv_lia | gzv_lia]).
    assert (UDST : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned m2 ia (ia + gz_avail_in g1))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_sub m2 ia (ia + Z.of_nat (length si1)));
          [exact UPB | gzv_lia | gzv_lia]).
     
    pose proof HCB1 as [[HW3 _] _]. cbn [cells_wf cell_wf] in HW3. destruct HW3 as (LJ1 & LX & LJ2 & _).
    replace (q1 + gz_avail_in g1 - q1) with (gz_avail_in g1) in HCB1 by gzv_lia.
    replace (q1 + gz_avail_in g1 - q1) with (gz_avail_in g1) in LX by gzv_lia.
    set (X := GzStateP.zbytes (gz_slice si1 q1 (q1 + gz_avail_in g1))) in *.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m2 ia _ 1 1 HCB1) as HSRC.
    cbn [firstn skipn cells_size csize] in HSRC.
    rewrite Nat.add_0_r, Z2Nat.id in HSRC by gzv_lia.
    destruct HSRC as [[_ HSRCb] _]. cbn [cells_bytes cbytes] in HSRCb. rewrite app_nil_r in HSRCb.
    pose proof (gzv_cb_flat3A m2 ia _ _ _ _ _ _ HCB1) as HFL.
    set (BUF := j1 ++ X ++ j2) in HFL.
    assert (HFL' : rw_cells psegsAUS m2 ia [CB (length si1) BUF]).
    { replace (length si1)
        with (Z.to_nat q1 + Z.to_nat (gz_avail_in g1) + (length si1 - Z.to_nat (q1 + gz_avail_in g1)))%nat by gzv_lia.
      exact HFL. }
    pose proof (gzv_cb_cut2A m2 ia (length si1) BUF (Z.to_nat (gz_avail_in g1)) HFL' ltac:(gzv_lia)) as HCUT.
    destruct (gzv_cb_twoA m2 ia _ _ _ _ HCUT) as (HDST & HRST).
    rewrite Z2Nat.id in HRST by gzv_lia.
     
    destruct (RTC m2 Q12) as ((_ & SB2) & _ & _ & (RM1 & RM2 & _) & (LG1 & LG2)).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C8
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m2 _ _ RM1 ltac:(gzv_lia) ltac:(gzv_lia)) as FG1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_cell_ro_C1 m2 _ _ RM2
                  ltac:(gzv_lia) ltac:(gzv_lia) ltac:(gzv_lia)) as FG2.
     
    set (moved := firstn (Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat q1) si1)).
    set (s' := moved ++ skipn (length moved) si1).
    set (g' := gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1)).
    assert (ET : vacA_tail (r, g1, e) = (if gz_size g1 <? gz_avail_in g1 then 1 else 0, g')).
    { unfold vacA_tail, GzPrintf_m.gzv_set_inb, GzPrintf_m.gzv_inb. cbv beta iota zeta.
      rewrite (proj2 (Z.eqb_neq _ _) A1), Hin1, HNX1. reflexivity. }
    rewrite ET.
    match goal with |- ExecF.evtF _ _ ?Q _ => set (QQ := Q) end.
     
    eapply (GzipPrintfVacateWalkAU.gzvac_after_comp_to_move_walkA RNG1 QQ (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xd0)) gp tp t0' t1'
              t2' s0' s1' (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3' t4' t5' t6' F' fc'
              m2 p (ia + q1) (gz_avail_in g1) ia (bv_unsigned sp)).
    - gzv_lia.
    - gzv_lia.
    - gzv_lia.
    - gzv_lia.
    - gzv_lia.
    - exact Es0.
    - exact Es1.
    - exact Es3.
    - exact Es4.
    - exact Es5.
    - exact Es7.
    - exact D136'.
    - exact D144.
    - exact D48.
    - exact BLK1.
    - exact (conj R1 R2).
    - exact Q2.
    - gzv_lia.
    - intros a0' a1' a2' s4'' s5'' s7'' Ea0 Ea1 Ea2 Es4' Es5' Es7'.
       
      eapply (ExecF.evtF_cut psegsAUS RNG1
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_memmoveWAU.amemmove_post (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xfc)) (Z_to_bv 64 (bv_unsigned sp + -80))
                   gp tp (Z_to_bv 64 (p + 136)) s1' s2' (Z_to_bv 64 (p + 48)) s4'' s5'' s6' s7'' s8 s9 s10 s11 F' fc'
                   a0' a2' X lo m2)).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_memmoveWAU.amemmove_spec RNG1 (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xfc))
                 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' (Z_to_bv 64 (p + 136)) s1' a0' a1' a2' b3 b4 b5 b6
                 b7 s2' (Z_to_bv 64 (p + 48)) s4'' s5'' s6' s7'' s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 lo X
                 (firstn (Z.to_nat (gz_avail_in g1)) BUF)
                 (64 * ((ia + q1) / 64)) (64 * ((ia + q1 + gz_avail_in g1 + 63) / 64))
                 (64 * (ia / 64)) (64 * ((ia + gz_avail_in g1 + 63) / 64))).
        - exact Q2.
        - rewrite USK. exact Q3.
        - rewrite USK. gzv_lia.
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH. gzv_lia.
        - first [exact LG1 | exact SB2 | exact LG2].
        - first [exact LG1 | exact SB2 | exact LG2].
        - first [exact LG1 | exact SB2 | exact LG2].
        - exact FG1.
        - exact FG2.
        - rewrite Ea1. exact HSRCb.
        - rewrite Ea2. exact LX.
        - rewrite Ea0, Ea2. exact HDST.
        - rewrite Ea1, Ea2, USK. left. gzv_lia.
        - rewrite Ea0, Ea2. left. gzv_lia.
        - rewrite Ea1, Ea2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_app_blk; [gzv_lia | exact AMS].
        - rewrite Ea0, Ea2. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_app_blk; [gzv_lia | exact AMD].
        - rewrite Ea1, Ea2. exact USRC.
        - rewrite Ea0, Ea2. exact UDST.
        - rewrite Ea2. exact NSZ.
        - rewrite Ea1, Ea2.
          exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win m2 (ia + q1) (gz_avail_in g1)
                          ltac:(gzv_lia) ltac:(gzv_lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; gzv_lia) WS)).
        - rewrite Ea0, Ea2.
          exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win m2 ia (gz_avail_in g1)
                          ltac:(gzv_lia) ltac:(gzv_lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; gzv_lia) WD)).
        - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win m2 (ia + q1) (gz_avail_in g1)
                          ltac:(gzv_lia) ltac:(gzv_lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; gzv_lia) WS)).
        - exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win m2 ia (gz_avail_in g1)
                          ltac:(gzv_lia) ltac:(gzv_lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; gzv_lia) WD)).
        - exact G3.
        - rewrite USK. eapply ExecF.rng_sub; [exact G1 | gzv_lia | gzv_lia].
        - rewrite Ea1, Ea2. eapply ExecF.rng_sub; [exact RI1 | gzv_lia | gzv_lia].
        - rewrite Ea0, Ea2. eapply ExecF.rng_sub; [exact RI1 | gzv_lia | gzv_lia].
        - exact WSS.
        - exact WSD. }
      intros ms3 HMV. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_memmoveWAU.amemmove_post in HMV.
      destruct HMV as (u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & m3 & -> & MU3 & WM3 & MI3
                       & ST3 & RW3).
      rewrite USK, Ea0, Ea2 in MU3. rewrite USK in ST3. rewrite Ea0, Ea2 in RW3.
       
      assert (SHK3 : forall a, 0 <= a < 2 ^ 47 -> m3 (wa (shadow_of a)) = m2 (wa (shadow_of a))).
      { intros a Ha. pose proof (A_OFFSH L RNG1 _ _ m2 ki a Q5 INBi Ha) as NSi. rewrite HAi in NSi.
        pose proof (gzv_shadow_belowA a lo Ha ltac:(gzv_lia)) as SL.
        pose proof (GzDpostSeqAU.sh_addrA a Ha) as SA.
        apply MU3. cbn [outside]. rewrite wa_unsigned by gzv_lia. repeat split; gzv_lia. }
      assert (OUT3 : forall a n, 0 <= a -> a + n <= ATOP -> (a + n <= ia \/ ia + gz_avail_in g1 <= a) ->
                     Frame.disjoint_from [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80);
                                          (ia, ia + gz_avail_in g1)] a n).
      { intros a n H0 H1 H2. cbn [Frame.disjoint_from]. repeat split; gzv_lia. }
      assert (C136_3 : rw_cells psegsAUS m3 (p + 136) [C8 (Z_to_bv 64 (ia + q1))]).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ D136' MU3 WM3). apply OUT3; cbn [cells_size csize]; gzv_lia. }
      assert (C144_3 : rw_cells psegsAUS m3 (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g1))]).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ D144 MU3 WM3). apply OUT3; cbn [cells_size csize]; gzv_lia. }
      assert (C48_3 : rw_cells psegsAUS m3 (p + 48) [C8 (Z_to_bv 64 ia)]).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ D48 MU3 WM3). apply OUT3; cbn [cells_size csize]; gzv_lia. }
      assert (C40_3 : rw_cells psegsAUS m3 (p + 40) [C4 (Z_to_bv 64 (gz_size g1))]).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ D40 MU3 WM3). apply OUT3; cbn [cells_size csize]; gzv_lia. }
      assert (Hc3 : rw_cells psegsAUS m3 p
                      (GzStateP.gz_cells g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21)).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ Hc1 MU3 WM3).
        apply OUT3; cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8]; gzv_lia. }
      assert (FR3 : rw_cells psegsAUS m3 (bv_unsigned sp + -80)
                      [CB 8 jk; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (Frame.rw_cells_transport psegsAUS _ m2 m3 _ _ FR2 MU3 WM3).
        cbn [Frame.disjoint_from cells_size csize]. repeat split; gzv_lia. }
      assert (BLK3 : gz_blkA m3 p).
      { pose proof BLK1 as (AL1 & SZ1b & RV1). split; [exact AL1|]. split; [| exact RV1].
        apply (GzLeafStateAU.shz0_agreeA psegsAUS m2 m3 p 248 ltac:(gzv_lia) ltac:(gzv_lia) SZ1b). intros x Hx. apply SHK3. gzv_lia. }
       
      eapply (GzipPrintfVacateWalkAU.gzvac_after_move_walkA RNG1 QQ (Z_to_bv 64 (AddrAUS.f_gz_vacate + 0xfc)) gp tp u0 u1 u2
                (Z_to_bv 64 (p + 136)) s1' a0' w1 w2 w3 w4 w5 w6 w7 s2' (Z_to_bv 64 (p + 48)) s4'' s5'' s6' s7''
                s8 s9 s10 s11 u3 u4 u5 u6 s0 s1 s2 s3 s4 s5 s6 s7 ra jk F' fc' m3 p (ia + q1) (gz_avail_in g1) ia
                (gz_size g1) (bv_unsigned sp) lo).
      + gzv_lia.
      + gzv_lia.
      + gzv_lia.
      + gzv_lia.
      + gzv_lia.
      + gzv_lia.
      + apply unsigned_lit. gzv_lia.
      + exact Es1.
      + exact Es2.
      + apply unsigned_lit. gzv_lia.
      + exact Es4'.
      + exact Es6.
      + exact Es7'.
      + exact C136_3.
      + exact C144_3.
      + exact C48_3.
      + exact C40_3.
      + exact BLK3.
      + exact (conj R1 R2).
      + exact ST3.
      + exact LOA.
      + gzv_lia.
      + exact SPH.
      + eapply ExecF.rng_sub; [exact G1 | gzv_lia | gzv_lia].
      + exact FR3.
      + exact SEP.
      + exact MI3.
      + intros sp' a0'' a1'' m4 Esp Ea0'' MU4 WM4 MI4 ST4 C136m C144m C48m C40m.
        apply ExecF.evtF_done. unfold QQ.
        apply gzv_word_eq in Esp. rewrite ESP in Esp. subst sp'.
        apply gzv_word_eq in Ea0''. subst a0''.
         
        assert (MU24 : munch [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80); (ia, ia + gz_avail_in g1);
                              (p + 136, p + 144)] m2 m4).
        { apply (Frame.munch_trans _ m2 m3 m4).
          - apply (Frame.munch_weaken [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80); (ia, ia + gz_avail_in g1)]);
              [| exact MU3].
            intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 I)).
          - apply (Frame.munch_weaken [(p + 136, p + 144)]); [| exact MU4].
            intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _). exact (conj H3 I). }
        assert (WM24 : Frame.wmono psegsAUS m2 m4) by exact (Frame.wmono_trans psegsAUS _ _ _ WM3 WM4).
        assert (M24 : forall a, 0 <= a < 2 ^ 64 ->
                        outside [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80); (ia, ia + gz_avail_in g1);
                                 (p + 136, p + 144)] a -> m4 (wa a) = m2 (wa a)).
        { intros a Ha HO. apply MU24. rewrite wa_unsigned by gzv_lia. exact HO. }
        assert (SHK24 : forall a, 0 <= a < 2 ^ 47 -> m4 (wa (shadow_of a)) = m2 (wa (shadow_of a))).
        { intros a Ha. pose proof (A_OFFSH L RNG1 _ _ m2 ki a Q5 INBi Ha) as NSi. rewrite HAi in NSi.
          pose proof (A_OFFSH L RNG1 _ _ m2 k1 a Q5 INB' Ha) as NSs. rewrite Hka1 in NSs.
          pose proof (gzv_shadow_belowA a lo Ha ltac:(gzv_lia)) as SL.
          pose proof (GzDpostSeqAU.sh_addrA a Ha) as SA.
          apply M24; [gzv_lia|]. cbn [outside]. repeat split; gzv_lia. }
         
        assert (EB : gz_blks g' = gz_blks g1).
        { change (gz_blks g') with ([gz_self g1; gz_path_blk g1] ++ [bi]
                   ++ (match gz_out g1 with Some (b, _) => [b] | None => [] end)
                   ++ (match gz_msg g1 with GzMsg b _ => [b] | GzNoMsg => [] end) ++ gz_strm_blks (gz_strm g1)).
          unfold gz_blks. rewrite Hin1. reflexivity. }
        assert (ND1 : stdpp.base.NoDup (gz_blks g1)) by exact (proj1 HIH1).
        assert (FB0 : forall a, (p <= a < p + 248 \/ GzStateBlkA.gz_blks_fpA (Lof d1 LBL')
                                   (GzStateBlkA.gz_ownedA (gz_set_in None g1)) a) ->
                        0 <= a < ATOP /\ ~ (ia <= a < ia + gz_avail_in g1)).
        { intros a [H | (b & kb & Hb & Hkb & Hr)].
          - split; [gzv_lia | gzv_lia].
          - destruct (gzv_owned0A g1 bi si1 Hin1 ND1 b Hb) as (Hb1 & Hne).
            assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
              by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                  exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
            assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                          /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
            split; [gzv_lia|]. intros Hai.
            assert (EK : kb = ki).
            { apply (BLK_EQ L RNG1 _ _ m2 kb ki a Q5 INb INBi Hr). rewrite HAi. gzv_lia. }
            subst kb. apply Hne.
            pose proof HIH1 as (_ & _ & HID).
            apply (HID b bi ki ki); [right; exact Hb1 | | exact Hkb | exact HKI' | reflexivity].
            unfold gz_blks. rewrite Hin1. apply in_or_app. right. apply in_or_app. left. simpl. left. reflexivity. }
        assert (KP0 : GzLeafRebuildAU.gz_stw_keepA (Lof d1 LBL') p (gz_set_in None g1) m2 m4).
        { unfold GzLeafRebuildAU.gz_stw_keepA. split; [| split].
          - intros a Ha NW. destruct (FB0 a Ha) as (RA & NI). unfold GzStateP.gz_state_w in NW.
            apply M24; [gzv_lia|]. cbn [outside]. repeat split; gzv_lia.
          - intros a Ha. destruct (FB0 a Ha) as (RA & _). apply SHK24. gzv_lia.
          - intros b kb Hb Hkb.
            assert (INb : In (GzCallAU.to_ablockS kb) (GzCallAU.gz_blocksA LB LBL' FK))
              by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
                  exact (LibBlkMapA.bmapA_In _ _ _ _ Hkb)).
            assert (HBb : 0 <= LibBlkMapA.ab3_addr kb /\ 0 <= LibBlkMapA.ab3_size kb
                          /\ LibBlkMapA.ab3_addr kb + LibBlkMapA.ab3_size kb <= ATOP) by exact (L3 _ _ _ _ _ _ Q5 INb).
            apply SHK24. gzv_lia. }
         
        assert (LM : length moved = Z.to_nat (gz_avail_in g1)).
        { unfold moved. rewrite length_firstn, length_skipn. gzv_lia. }
        assert (LS' : length s' = length si1).
        { unfold s'. rewrite length_app, length_skipn, LM. gzv_lia. }
        assert (BLS' : GzWrite_m.byte_list s').
        { unfold GzWrite_m.byte_list, s', moved. apply Forall_app. split.
          - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_forall_firstn.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_forall_skipn. exact Hbl0.
          - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_forall_skipn. exact Hbl0. }
        assert (ESL : gz_slice s' 0 (gz_avail_in g1) = gz_slice si1 q1 (q1 + gz_avail_in g1)).
        { unfold gz_slice, s'. rewrite Z.sub_0_r. cbn [Z.to_nat skipn].
          rewrite firstn_app, LM, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
          assert (FM : firstn (Z.to_nat (gz_avail_in g1)) moved = moved) by (apply firstn_all2; gzv_lia).
          rewrite FM. unfold moved.
          replace (q1 + gz_avail_in g1 - q1) with (gz_avail_in g1) by gzv_lia. reflexivity. }
         
        assert (RW4 : rw_cells psegsAUS m4 ia [CB (Z.to_nat (gz_avail_in g1)) X]).
        { apply (Frame.rw_cells_transport psegsAUS [(p + 136, p + 144)] m3 m4 _ _ RW3 MU4 WM4).
          cbn [Frame.disjoint_from cells_size csize]. split; [gzv_lia | exact I]. }
        assert (RST4 : rw_cells psegsAUS m4 (ia + gz_avail_in g1)
                         [CB (length si1 - Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat (gz_avail_in g1)) BUF)]).
        { apply (Frame.rw_cells_transport psegsAUS _ m2 m4 _ _ HRST MU24 WM24).
          cbn [Frame.disjoint_from cells_size csize]. repeat split; gzv_lia. }
        assert (NB : rw_cells psegsAUS m4 ia
                       [CB 0 []; CB (Z.to_nat (gz_avail_in g1)) X;
                        CB (length si1 - Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat (gz_avail_in g1)) BUF)]).
        { apply gzv_cb_cons0A.
          apply (GzDirectPfSAUK.rw_cells_app_atD m4 ia [CB (Z.to_nat (gz_avail_in g1)) X] _ (ia + gz_avail_in g1));
            [exact RW4 | exact RST4 | cbn [cells_size csize]; gzv_lia]. }
        assert (NEWIN : GzLeafStateAU.buf_okA m4 (Lof d1 LBL') (Some (bi, s')) ia (fst (gz_in_live g'))
                          (snd (gz_in_live g'))).
        { assert (ELn : gz_in_live g' = (0, 0 + gz_avail_in g1)).
          { change (gz_in_live g') with (if gz_avail_in g1 =? 0 then (0, 0) else (0, 0 + gz_avail_in g1)).
            rewrite (proj2 (Z.eqb_neq _ _) A1). reflexivity. }
          rewrite ELn. cbn [fst snd]. rewrite Z.add_0_l.
          unfold GzLeafStateAU.buf_okA. cbv beta iota.
          rewrite Z.sub_0_r, LS', ESL.
          split; [exists ki; exact (conj HKI' (conj HAi HNi1)) |].
          split; [gzv_lia|]. split; [gzv_lia|].
          split; [exists [], (skipn (Z.to_nat (gz_avail_in g1)) BUF); exact NB |].
          apply (GzLeafStateAU.blk_shA_agree m2 m4 ia _ ltac:(gzv_lia) (conj SHZ1 AMI1)).
          - apply SHK24. gzv_lia.
          - intros x Hx. apply SHK24. gzv_lia. }
         
        assert (REST4 : GzLeafStateAU.gzrestA gz_defrep gz_infrep m4 (Lof d1 LBL') p g' pa1 ma1 ia oa1)
          by exact (gzv_rest_newinA m2 m4 (Lof d1 LBL') p g1 pa1 ma1 ia oa1 bi si1 s' (GpBuf 0) Hrest1 Hap1 WM24 Hin1
                      KP0 NEWIN).
        assert (CELLS4 : rw_cells psegsAUS m4 p
                           (GzStateP.gz_cells g' pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21))
          by exact (gzv_cells_set136nA m3 m4 p g1 pa1 ma1 ia oa1 nx1 st1' jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21
                      (Some (bi, s')) Hc3 A1 MU4 WM4 C136m).
        assert (BLK4 : gz_blkA m4 p).
        { pose proof BLK1 as (AL1 & SZ1b & RV1). split; [exact AL1|]. split; [| exact RV1].
          apply (GzLeafStateAU.shz0_agreeA psegsAUS m2 m4 p 248 ltac:(gzv_lia) ltac:(gzv_lia) SZ1b). intros x Hx. apply SHK24. gzv_lia. }
        assert (REP4 : repA m4 (Lof d1 LBL') p g').
        { exists pa1, ma1, ia, oa1, nx1, st1', jk1, hw1, ef1, rs1, fn1, ni1, no1, ao1, p11, p21, z11, z21.
          split; [exists k1; exact (conj Hk1 (conj Hka1 Hks1)) |].
          split; [exact CELLS4|].
          split; [exact LQ1|]. split; [exact LQ2|]. split; [exact LQ3|]. split; [exact LQ4|].
          split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_ranges_newin g1 bi s' Hrg1 BLS')|].
          split; [exact REST4|].
          split; [intros E; destruct (Hbf1 E) as (E2 & _); rewrite Hin1 in E2; discriminate E2|].
          split; [exact Hmd1|].
          split; [| exact BLK4].
          intros b0 k Hb Hk. apply (Hap1 b0 k); [| exact Hk].
          unfold GzStateBlkA.gz_ownedA in Hb |- *. rewrite EB in Hb. exact Hb. }
        assert (WOK' : GzWriteRun.gz_wokwc g')
          by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_move g1 bi si1 q1 s' HWOK1 HSZ1 Hin1
                      HNX1 ltac:(gzv_lia) QL0 QLA LS' BLS').
        assert (WIc4 : GzCallAU.gz_whinv_cA psegsAUS m4 (Lof d1 LBL') p g').
        { split; [exact WOK'|]. intros _. exists bi, s', ki.
          split; [reflexivity|]. split; [exact HKI'|].
          change (rw_cells psegsAUS m4 (p + 136) [C8 (Z_to_bv 64 (LibBlkMapA.ab3_addr ki + 0))]).
          rewrite Z.add_0_r, HAi. exact C136m. }
        assert (HIH4 : GzStateBlkA.gz_in_heapA (Lof d1 LBL') g' LBL').
        { unfold GzStateBlkA.gz_in_heapA. rewrite EB. exact HIH1. }
        assert (HWC4 : whandle_cA m4 d1 LBL' p g') by exact (conj HMODE1 (conj REP4 (conj HHAVE1 (conj WIc4 HIH4)))).
         
        assert (OKW2 : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL' FK) lo (bv_unsigned sp)
                         (GzStateBlkA.gzfpA (Lof d LBL) p g)
                         [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80); (ia, ia + gz_avail_in g1);
                          (p + 136, p + 144)]).
        { constructor; [left; cbn [fst snd]; gzv_lia |].
          constructor.
          { right. split.
            - exists ki. split; [exact INBi|]. cbn [fst snd]. rewrite HAi. gzv_lia.
            - intros a Ha. cbn [fst snd] in Ha. unfold GzStateBlkA.gzfpA. right. exists bi, ki.
              split; [unfold gz_blks; rewrite Hin; apply in_or_app; right; apply in_or_app; left; simpl; left;
                      reflexivity |].
              split; [exact HBS|]. split; [exact Hki|]. rewrite HAi. gzv_lia. }
          constructor; [| constructor]. right. split.
          - exists k1. split; [exact INB'|]. cbn [fst snd]. rewrite Hka1. gzv_lia.
          - intros a Ha. cbn [fst snd] in Ha. unfold GzStateBlkA.gzfpA. left. gzv_lia. }
        assert (HXS : forall a, bv_unsigned sp - VDEPTH <= a < bv_unsigned sp ->
                        ~ GzStateBlkA.gzfpA (Lof d LBL) p g (shadow_of a)).
        { intros a Ha XA. unfold GzStateBlkA.gzfpA in XA.
          destruct XA as [XA | (b & kb & Hb & _ & Hkb & XA)].
          - apply (A_OFFSH L RNG _ _ m ks a P1 (gzv_in_blocksA LB LBL FK ks KSL) ltac:(gzv_lia)). rewrite HAs. gzv_lia.
          - assert (INb : In kb LBL) by exact (GzLeafStateAU.gz_in_heapA_blk _ g LBL b kb HIH Hb Hkb).
            exact (A_OFFSH L RNG _ _ m kb a P1 (gzv_in_blocksA LB LBL FK kb INb) ltac:(gzv_lia) XA). }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_postA. cbv beta iota.
        unfold GzWriteSAU.gz_w_postAU. cbv beta iota.
        exists u0, u1, u2, a1'', w2, w3, w4, w5, w6, w7, u3, u4, u5, u6, F', fc', m4, LBL'.
        split; [reflexivity|].
        split.
        { exact (gzv_callee_postA T L RNG m m1 m2 m4 st d LB LBL FK ra sp tp fc lo B _ st1 d1 LBL' fc' RNG1
                   [(bv_unsigned sp + -80 - 2224, bv_unsigned sp + -80); (ia, ia + gz_avail_in g1); (p + 136, p + 144)]
                   Hpre MU1 WM1 CP MU24 WM24 OKW2 MI4 ST4 HXS). }
        split; [exact HBK|]. split; [exact HLK|].
        split; [exact HWC4|].
        split.
        { split; [| exact KOUT]. intros b s0x E. destruct (KIN b s0x E) as (s1x & E1 & EL). rewrite Hin1 in E1.
          injection E1 as <- _. exists s'. split; [reflexivity | exact EL]. }
        split; [change (gz_avail_in g') with (gz_avail_in g1); exact HAV1|].
        split.
        { intros Hr0. split; [exact HMODE1|]. split; [exact REP4|]. split; [exact HHAVE1|]. split; [| exact HIH4].
          split; [| exact (proj2 WIc4)].
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzVacatePf.vac_wokwc_strict; [exact WOK'|]. intros _. split.
          - intros a' E. change (gz_next_in g') with (GpBuf 0) in E. discriminate E.
          - intros q' E Hpos. change (gz_next_in g') with (GpBuf 0) in E. injection E as <-.
            change (gz_avail_in g') with (gz_avail_in g1). change (gz_size g') with (gz_size g1).
            revert Hr0. destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [LT | GE]; intros Hr0;
              [cbn in Hr0; discriminate Hr0 | gzv_lia]. }
        intros Hr1. revert Hr1. destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [LT | GE]; intros Hr1.
        * split; [reflexivity|]. split; [reflexivity | exact LT].
        * exfalso. apply Hr1. reflexivity.
  Qed.

   
   
   
  Lemma gzv_comp_routeA : forall T L RNG
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (p : Z) (g : gzst) (lo B q : Z),
    Tc <= T ->
    bv_unsigned a0 = p -> whandle_cA m d LBL p g -> gz_size g <> 0 ->
    gz_next_in g = GpBuf q -> gz_size g < q + gz_avail_in g ->
    GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
    call_preA VDEPTH T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    ImplA.implMDA RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA RESV g d) st
      (VPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB LBL FK lo B p m RNG g d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_vacate) fc None m (seg_rom psegsAUS)).
  Proof.
    intros T L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B q HT Ha0 HW HSZ HNX NOROOM HLP Hpre.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipPrintfVacateSpecAU.gz_vacate_zA.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftThenA.zliftS_thenA (ModelA.amallocD RESV) ModelA.afreeD RNG _ _
              ZHooksD.G0 _
              (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 0) _ vacA_tail d st).
    - unfold GzPrintf_m.vacate_x. rewrite HNX. rewrite (proj2 (Z.leb_gt _ _) NOROOM). reflexivity.
    - intros [[r g1] e] g0. unfold vacA_tail. cbv beta iota zeta delta [fst snd].
      destruct (gz_avail_in g1 =? 0); reflexivity.
    - exact (gzv_comp_headA T L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B q HT Ha0 HW HSZ HNX NOROOM HLP Hpre).
    - intros a1' g1' _ d1 st1 RNG1 ms1
        (m1 & jk & s0' & s1' & s2' & s3' & s4' & s5' & s6' & s7' & MU1 & WM1 & FR & Es0 & Es1 & Es3 & Es4 & Es5 & Es7
         & Es2 & Es6 & HQ).
      destruct a1' as [[r g1] e].
      destruct (Z.eq_dec (gz_avail_in g1) 0) as [A1 | A1].
      + exact (gzv_comp0_tailA T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo B q
                 r g1 e d1 st1 RNG1 ms1 m1 jk s0' s1' s2' s3' s4' s5' s6' s7' HW HSZ HNX Hpre MU1 WM1 FR
                 Es0 Es1 Es3 Es4 Es5 Es7 HQ A1).
      + exact (gzv_comp1_tailA T L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL FK p g lo B q
                 r g1 e d1 st1 RNG1 ms1 m1 jk s0' s1' s2' s3' s4' s5' s6' s7' HW HSZ HNX Hpre MU1 WM1 FR
                 Es0 Es1 Es3 Es4 Es5 Es7 Es2 Es6 HQ A1).
  Qed.

   
   
   
  Theorem gz_vacate_proofA : forall T, Tc <= T ->
    @GzipPrintfVacateSpecAU.gz_vacate_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA
      sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
      gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A
      STRERR_DEPTH_A ERRNO_DEPTH_A T.
  Proof.
    intros T HT. unfold GzipPrintfVacateSpecAU.gz_vacate_stmtA.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m AL RNG st d
      LB LBL FK p g lo B Ha0 HW HSZ HNULL HLP Hpre.
    destruct (gz_next_in g) as [q | a] eqn:HNX.
    - destruct (Z.leb_spec (q + gz_avail_in g) (gz_size g)) as [ROOM | NOROOM].
      + exact (gzv_room_routeA T AL RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B q Ha0 HW HSZ HNX ROOM Hpre).
      + exact (gzv_comp_routeA T AL RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B q HT Ha0 HW HSZ HNX NOROOM HLP Hpre).
    - destruct (HNULL a eq_refl) as [Ha HAV]. subst a.
      exact (gzv_null_routeA T AL RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 HW HSZ HNX HAV Hpre).
  Qed.
End GzVacatePfA.
