(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipMessageEntryAU GzipMessageAllocationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectMemoryAU GzipMessageModelAU.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzOpenSAU ZliftSKitA GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorCasesAU GzErrNullAU GzErrorWalkSAU GzipErrorWalkMoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorMsgKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorNullKitSAU GzErrorCellsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA CalleeI6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKitSAU GzErrorMsgRouteKit2SAU GzErrorMsgRouteKit3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseDPathSAU GzErrorMsgPreMallocSAU GzErrorMsgPre2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipMallocSpecAU GzipErrorAllocPostAU GzipErrorDeniedHandleAU GzErrMsgH3A.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzErrorCaseDSAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
   
  Hypothesis K_RAUXV : GzCallAU.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallAU.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallAU.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallAU.GZA_ERRNO_KEEP psegsAUS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallAU.GZA_RT_HEAP AHEAPS rt_cellsS.
  Hypothesis K_GLOB : GzCallAU.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallAU.GZA_STKSH_KEEP rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallAU.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis HMALLOC : @GzipMallocSpecAU.malloc_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK.
  Hypothesis HMDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= GZERROR_DEPTH_SA.
  Hypothesis HSDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= GZERROR_DEPTH_SA.
  

  Hypothesis H_TAIL8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.
  Hypothesis H_RTC : forall m : mem, rt_cellsS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m.
  

  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis W_LOC : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
   
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
   
  Hypothesis APRES_STK : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis APRES_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis APRES_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Lemma malloc_keeps_path L RNG R st st' LB LBL LBL' FK m m' sp tp (p : Z) g ks :
    tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG st (GzCallAU.gz_blocksA LB LBL FK) m ->
    AHEAPS L R st' (GzCallAU.gz_blocksA LB LBL' FK) m' ->
    apresS (GzCallAU.gz_blocksA LB LBL FK) sp (fun x => False \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp x) m m' ->
    (forall k, In k LBL -> In k LBL') ->
    In ks LBL -> LibBlkMapA.ab3_addr ks = p -> 248 <= LibBlkMapA.ab3_size ks ->
    GzipMessageEntryAU.path_at_malloc LBL m p g -> GzipMessageEntryAU.path_at_malloc LBL m' p g.
  Proof.
    intros -> before after kept listed self addr size (pa & kp & path & loc & cap & apart & pointer & data & shadow).
    assert (live : forall blocks k, In k blocks -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB blocks FK)).
    { intros blocks k member. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
    assert (carry : forall k a cs, In k LBL -> LibBlkMapA.ab3_addr k <= a ->
        a + Z.of_nat (cells_size cs) <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
        rw_cells psegsAUS m a cs -> rw_cells psegsAUS m' a cs).
    { intros k a cs member low high cells.
      pose proof (rw_cells_bound psegsAUS _ _ _ cells) as [start stop].
      assert (agree : forall x, a <= x < a + Z.of_nat (cells_size cs) ->
                m' (wa x) = m (wa x) /\ (wview psegsAUS m (wa x) <> None -> wview psegsAUS m' (wa x) <> None)).
      { intros x range. apply (C_APRES _ _ _ _ _ x kept); [lia| |].
        - apply (C_HEAP _ _ _ k (live LBL k member)). lia.
        - intros [impossible|sys]; [exact impossible|].
          apply (X_OFFH L RNG _ _ _ _ x before (live LBL k member)); [change (LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k); lia|exact sys]. }
      apply (GzLeafKeepAU.rw_cells_agree_wkA m m' a cs cells).
      - intros x range. exact (proj2 (agree x range)).
      - intros x range. exact (proj1 (agree x range)). }
    exists pa, kp. split; [exact path|]. split; [exact loc|]. split; [exact cap|]. split; [exact apart|].
    split; [apply (carry ks); [exact self|lia|cbn; lia|exact pointer]|].
    split; [apply (carry kp); [exact path|lia|cbn; lia|exact data]|].
    destruct kp as [[id base] n]. change (base = pa) in loc. subst base. change (Z.of_nat (length (gz_path g)) + 1 <= n) in cap.
    pose proof (rw_cells_bound psegsAUS _ _ _ data) as [pos bound].
    assert (same : forall x, pa <= x < pa + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))).
    { intros x range. exact (GzFreeStepSAU.gz_blk_shadow_sameA AI _ _ _ _ _ _ _ _ _ _ id pa n x
        before after (live LBL _ path) (live LBL' _ (listed _ path)) range). }
    apply (GzLeafStateAU.blk_shA_agree m m' pa _ pos shadow); intros; apply same; lia.
  Qed.
  

  Lemma gecdo_malloc_midA : forall (L : alayout) (RNG RNG' : footprint) (m4 m5 : mem) (st st' : PStateA) (d d' : DSA)
      (LB LBL LBL' : list ablk3) (FK : list ablock) (sp tp : word) (fc' : bv 32) (lo B p : Z) (kS : ablk3)
      (e ma : Z) (FRc : list cell),
    tp = Z_to_bv 64 RATPA ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m4 ->
    In kS LBL -> LibBlkMapA.ab3_addr kS = p -> 248 <= LibBlkMapA.ab3_size kS -> GzHandleSAU.gz_blkA m4 p ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo + 80 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rw_cells psegsAUS m4 (bv_unsigned sp + -80) FRc -> Z.of_nat (cells_size FRc) = 80 ->
    rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 e)] -> rw_cells psegsAUS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    @GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK
      (Z_to_bv 64 (bv_unsigned sp + -80)) tp L RNG LB LBL FK (fun _ => False) lo m4 st' d' m5 LBL' fc' B RNG' ->
    In kS LBL' /\ rw_cells psegsAUS m5 (bv_unsigned sp + -80) FRc
    /\ rw_cells psegsAUS m5 (p + 120) [C4 (Z_to_bv 64 e)] /\ rw_cells psegsAUS m5 (p + 128) [C8 (Z_to_bv 64 ma)]
    /\ GzHandleSAU.gz_blkA m5 p /\ GzHandleSAU.gz_fpA RNG' p
    /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ mem_inv psegsAUS m5 /\ stk psegsAUS m5 lo (bv_unsigned sp - 80).
  Proof.
    intros L RNG RNG' m4 m5 st st' d d' LB LBL LBL' FK sp tp fc' lo B p kS e ma FRc
      X1 HA4 IkS AkS SkS BLK HP0 HPB LOA LO80 S47 FSTK FIMG FR4 SZF C120 C128 Hpost.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z in SPR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    rewrite USP in STK2, AP2.
     
    assert (IkS' : In kS LBL').
    { destruct (KP2 kS IkS) as [H|H]; [exact H|]. exfalso. exact (H p ltac:(lia)). }
    assert (INBs : In (GzCallAU.to_ablockS kS) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    assert (INBs' : In (GzCallAU.to_ablockS kS) (GzCallAU.gz_blocksA LB LBL' FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS').
     
    assert (KEEP : forall a, 0 <= a < 2 ^ 64 -> aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) a ->
               ~ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a ->
               m5 (Mem.wa a) = m4 (Mem.wa a)
               /\ (wview psegsAUS m4 (Mem.wa a) <> None -> wview psegsAUS m5 (Mem.wa a) <> None)).
    { intros a Ha HC HS. apply (C_APRES _ _ _ m4 m5 a AP2 Ha HC). intros [H|H]; [exact H | exact (HS H)]. }
     
    assert (FRK : forall a, bv_unsigned sp - 80 <= a < bv_unsigned sp ->
               m5 (Mem.wa a) = m4 (Mem.wa a)
               /\ (wview psegsAUS m4 (Mem.wa a) <> None -> wview psegsAUS m5 (Mem.wa a) <> None)).
    { intros a Ha. apply KEEP; [lia | apply C_ABOVE; lia |].
      intros H. rewrite X1 in H. pose proof (X_BELOW a H). lia. }
     
    assert (HDK : forall a, p <= a < p + 248 ->
               m5 (Mem.wa a) = m4 (Mem.wa a)
               /\ (wview psegsAUS m4 (Mem.wa a) <> None -> wview psegsAUS m5 (Mem.wa a) <> None)).
    { intros a Ha. apply KEEP.
      - lia.
      - apply (C_HEAP _ _ a kS INBs). lia.
      - intros H. rewrite X1 in H.
        (apply (X_OFFH L RNG _ _ m4 (GzCallAU.to_ablockS kS) a HA4 INBs); [| exact H];
           cbn [GzCallAU.to_ablockS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size];
           unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in AkS, SkS; lia). }
    split; [exact IkS'|].
    split.
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m4 m5 _ FRc FR4).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZF in Ha. exact (proj2 (FRK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. rewrite SZF in Ha. exact (proj1 (FRK a ltac:(lia))). }
    split.
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m4 m5 _ _ C120).
      - intros a Ha Hw. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj2 (HDK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj1 (HDK a ltac:(lia))). }
    split.
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m4 m5 _ _ C128).
      - intros a Ha Hw. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj2 (HDK a ltac:(lia)) Hw).
      - intros a Ha. cbv beta in Ha. cbn [cells_size csize] in Ha. exact (proj1 (HDK a ltac:(lia))). }
     
    destruct BLK as (AL & SZ & RV).
    assert (SHK : forall x, p <= x < p + 248 -> m5 (Mem.wa (shadow_of x)) = m4 (Mem.wa (shadow_of x))).
    { intros x Hx. destruct kS as [[pid addr] n]. change (addr = p) in AkS. change (248 <= n) in SkS.
      exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m4 L RNG' _ _ m5 pid addr n x HA4 AH2 INBs INBs' ltac:(lia)). }
    split.
    { split; [exact AL|]. split; [| exact RV].
      exact (GzLeafStateAU.shz0_agreeA psegsAUS m4 m5 p 248 HP0 ltac:(lia) SZ SHK). }
    split.
    { destruct (L4 _ _ _ _ _ kS AH2 INBs') as (R1 & R2). rewrite AkS in R1, R2.
      assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      split.
      - exact (ExecF.rng_sub RNG' p (LibBlkMapA.ab3_size kS) p 248 R1 (Z.le_refl p) ltac:(lia)).
      - exact (ExecF.rng_sub RNG' (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS))) (shadow_of p)
                 (Z.of_nat (nshz p 248)) R2 (Z.le_refl _) ltac:(lia)). }
    split; [exact (AFpZone.rng_fpk L RNG RNG' _ _ FPK FSTK (AFpZone.zapart_atop L _ _ LOA))|].
    split.
    { (apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK FIMG); apply AFpZone.zapart_img;
         unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI; lia). }
    split; [exact MI2 | exact STK2].
  Qed.
   
  Lemma after_allocation :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z) (ms : machine_state),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      0 < p -> gz_s32 err ->
      GzipErrorCasesAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      GzipErrorCasesAU.gzerr_aefA d = true ->
      GzipMessageAllocationAU.prefix AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
        sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS RESV GZERROR_DEPTH_SA
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B ms ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st
        (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
           rt_cellsS glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
           L RNG LB LBL FK lo B p g (LibBlkMapA.bmapA (DState.d_blocks d) LBL) m d) ms.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B ms Em NEM Hp Herr Hmsg HPO Hrep Hheap Hloc Hpre AB prefix.
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    eapply (GzipMessageModelAU.denied RESV RNG g err s d st _ _ _ Em NEM AB).
    - exact prefix.
    - intros d1 st1 RNG1 ms1 (before & ready & HQ1).
      destruct ready as (ks & j8 & m2 & m3 & m4 & t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c &
      t3c & t4c & t5c & t6c & -> & INS & Hka & Hkz & HP0 & HPB & HQA & LOA & LO80 & S47 & FSTK & FIMG & SEP & X1 & P1 & HB & P15 & MU12 & WM12 & WFX & PRE2 & CHG3 & MI3 & PRE3 & CHG4 & MI4 & ST4 & PRE4 & PREM & FR4 & C120d & C128d & BLK4 & path4 & USP).
      pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
      pose proof (proj1 (proj1 PRE4)) as HA4.
      destruct HQ1 as (t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & m5 & LBL5 & ar
                       & -> & CP5 & BK5 & LK5 & MR5).
      destruct MR5 as (-> & -> & ->).
      rewrite (GzipMessageEntryAU.gecdo_ret_pcA (AddrAUS.f_gz_error + 248) ltac:(vm_compute; reflexivity)).
      destruct (gecdo_malloc_midA L RNG RNG1 m4 m5 st st1 d _ LB LBL LBL FK sp tp fc lo B p ks err 0 _ X1 HA4 INS Hka
                  Hkz BLK4 HP0 HPB LOA LO80 S47 FSTK FIMG FR4 ltac:(reflexivity) C120d C128d CP5)
        as (IkS5 & FR5 & C120e & C128e & BLK5 & FPA5 & FSTK5 & FIMG5 & MI5 & ST5).
       
      apply (GzipErrorWalkMoreAU.gea_m_oomA RNG1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               ra s0 s1 s2 s3 s4 s5 s6 s7 j8 F fc m5 lo p (Z_to_bv 64 err) (Z_to_bv 64 0)).
      + lia.
      + lia.
      + exact MI5.
      + exact ST5.
      + exact FR5.
      + exact LO80.
      + exact LOA.
      + exact S47.
      + exact FSTK5.
      + exact C128e.
      + exact C120e.
      + exact BLK5.
      + exact FPA5.
      + exact SEP.
      + intros m6 MU6 WM6 MI6 ST6 C128c C120c SZ6.
        apply ExecF.evtF_done.
        unfold GzOpenSAU.gz_error_postDA. exists F, fc. split; [intros; reflexivity|].
        unfold GzOpenSAU.gz_error_postCA. cbv beta iota.
        do 15 eexists. exists m6, LBL. split; [reflexivity|].
        assert (POST : GzOpenSAU.cpostA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
                 rt_cellsS glob_shzS GZERROR_DEPTH_SA sp tp L RNG LB LBL FK
                 (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) lo m st1
                 (DState.sd_alloc_n (DState.sd_t d (GzMallocCalleeSAU.malloc_tA d DslZlibS.ENOMEM)) (DslBytes.m32 (DState.d_alloc_n d + 1)))
                 m6 LBL fc B RNG1).
        { assert (stack3 : stk psegsAUS m3 lo (bv_unsigned sp - 80)).
          { destruct PRE3 as [(_ & _ & _ & _ & _ & sys3 & _) _].
            destruct (L1 _ _ _ _ _ _ sys3) as (_ & stack3 & _). now rewrite USP in stack3. }
          eapply (GzipErrorAllocPostAU.gecdo_fold_mallocA AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
            sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS
            L1 L2 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES A_TRANS A_MONO HPF C_APRES
            APRES_STK APRES_LIST APRES_SHIFT C_STKSH X_STKSH _ _ _ _ _ L RNG RNG1 m m2 m3 m4 m5 m6 st st1 d _
            LB LBL LBL FK ra _ _ _ sp tp fc fc lo B p _ ks Hpre0 HMDEPTH MU12 WM12 WFX PRE2 CHG3 MI3 stack3
            PRE3 CHG4 MI4 ST4 PRE4 CP5 MU6 WM6 IkS5 Hka Hkz
            ltac:(intros a window; unfold GzOpenSAU.gz_error_xA; tauto) MI6 ST6). }
        split; [exact POST|].
        split; [intros x e hx; left; exact hx|]. split; [exact LK5|].
        split; [|split; [apply GzErrorNullKitSAU.gzerr_null_heapA; assumption|intros x e hx _; exact hx]].
        pose proof POST as ((fp6 & inv6 & stk6 & aux6 & heap6 & _ & preserve & _) & _).
        assert (kept : forall k a, In k LBL -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
            ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
            m6 (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m6 (wa a) <> None)).
        { intros k a hk ha offe offm.
          assert (live : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
          { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
          destruct (HB k (in_or_app _ _ _ (or_intror hk))) as (addr & sz & top).
          eapply (C_APRES _ _ _ _ _ a preserve); [lia|exact (C_HEAP _ _ a k live ha)|].
          intros [[he|[hm|(b0 & freed & _)]]|sys]; [contradiction|contradiction| |].
          - unfold gz_msg_freed in freed. rewrite Em in freed. discriminate.
          - rewrite X1 in sys. apply (X_OFFH L RNG _ _ m (GzCallAU.to_ablockS k) a P1 live); [exact ha|exact sys]. }
        exact (GzipErrorDeniedHandleAU.rebuild AI gz_defrep gz_infrep L RNG (ModelA.psa_m st) L RNG1
            (ModelA.psa_m st1) LB LBL FK m m6 (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g
            FDK FIK P1 heap6 Hrep Hheap Em kept C120c C128c).
  Qed.

  Theorem gzerr_caseD_oomA :
    @GzipErrorCasesAU.gzerr_caseD_oom_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
      sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep
      gz_infrep GZERROR_DEPTH_SA LOCPS.
  Proof.
    unfold GzipErrorCasesAU.gzerr_caseD_oom_stmtA, GzipErrorCasesAU.gzerr_case_stmtA.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err msg lo B (Em & (s & ->) & NEM & AB) Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap
           Hloc Hpre.
    eapply after_allocation; try eassumption.
    eapply GzipMessageAllocationAU.through_call with (AI := AI) (gz_defrep := gz_defrep) (gz_infrep := gz_infrep)
        (str_out := str_out) (aclientS := aclientS) (LOCPS := LOCPS) (s := s) (g := g) (p := p) (err := err)
        (L := L) (LB := LB) (LBL := LBL) (FK := FK) (st := st) (d := d) (lo := lo) (B := B);
        first [eassumption|congruence].
  Qed.
End GzErrorCaseDSAU.
