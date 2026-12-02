(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrPfAU GzRdOpsNrLeafPfAU WriterRepFrameAU GzAvailIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteLeafPfAU GzWriteFPfAU GzWriteIdleWalk2AU GzWriteIdlePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzDpostSeqAU ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePf2AU GzWriteIdleWalkAU GzWriteWPreWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU.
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

#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzErrWhinvA.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation blocksA := GzCallAU.gz_blocksA.
  #[local] Abbreviation errxA := GzOpenSAU.gz_error_xA.

  Hypothesis K_CL : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  
  Hypothesis K_CH : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  
  Hypothesis K_BEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  
  Hypothesis K_OXS : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  
  Hypothesis K_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.

  Lemma gz_error_whinv_keptA :
    forall (AL : alayout) (RNG RNG1 : footprint) (sa sa1 : astateA) (LB LBL LBL1 : list ablk3) (FK : list ablock)
           (m m1 m2 : mem) (d d1 : DSA) (p spc : Z) (g g1 : gzst),
      AHEAPS AL RNG sa (blocksA LB LBL FK) m ->
      LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      GzCallAU.gz_whinvA psegsAUS m1 (bmapA (DState.d_blocks d) LBL) p g ->
      AHEAPS AL RNG1 sa1 (blocksA LB LBL1 FK) m2 ->
      LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL1 ->
      apresS (blocksA LB LBL FK) spc
        (fun a => errxA (bmapA (DState.d_blocks d) LBL) p g a \/ xsysA (Z_to_bv 64 RATPA) a) m1 m2 ->
      GzCallAU.gz_lkeepA d d1 LBL LBL1 ->
      (forall (b : N) (e : aptrA * Z), ZHooksD.blk_lookup b (DState.d_blocks d) = Some e ->
         gz_msg_freed g <> Some b -> ZHooksD.blk_lookup b (DState.d_blocks d1) = Some e) ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d1) LBL1) g1 LBL1 ->
      GzWriteRun.gz_wokw g1 -> gz_in g1 = gz_in g -> gz_size g1 = gz_size g -> gz_next_in g1 = gz_next_in g ->
      GzCallAU.gz_whinvA psegsAUS m2 (bmapA (DState.d_blocks d1) LBL1) p g1.
  Proof.
    intros AL RNG RNG1 sa sa1 LB LBL LBL1 FK m m1 m2 d d1 p spc g g1
           AH0 LR0 Hrep HIH2 WH1 AH2 LR1 AP1 LK1 LKP HIH1 HWK1 EIN ESZ ENI.
    destruct WH1 as (_ & HWC1).
    split; [exact HWK1 |].
    intros NZ. rewrite ESZ in NZ.
      destruct (HWC1 NZ) as (bi & si & ki & HGI & HLI & HCI).
      pose proof HIH2 as (ND0' & HIN0 & INJ0).
      destruct (PublicWriteFrameAU.w0_bmap_lookupA _ _ bi ki LR0 HLI) as (ei & HEI & HIDI).
      assert (NFI : gz_msg_freed g <> Some bi).
      { intros HF. exact (PublicWriteFrameAU.w0_freed_not_inA g bi si HF HGI ND0'). }
      pose proof (LKP bi ei HEI NFI) as HEI1.
      pose proof (LK1 bi ei ki HEI HEI1 HLI) as HKI1.
      pose proof HIH1 as (_ & HIN1 & _).
      assert (INI1 : In bi (gz_blks g1)).
      { unfold gz_blks. rewrite EIN, HGI.
        apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      destruct (HIN1 bi INI1) as (ki' & HLI' & HKI').
      destruct (PublicWriteFrameAU.w0_bmap_lookupA _ _ bi ki' LR1 HLI') as (ei' & HEI' & HIDI').
      rewrite HEI1 in HEI'. injection HEI' as <-.
      assert (EK : ki' = ki).
      { apply (K_IDEQ AL RNG1 _ _ m2 ki' ki AH2).
        - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact HKI'.
        - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact HKI1.
        - rewrite HIDI', HIDI. reflexivity. }
      subst ki'.
      exists bi, si, ki. split; [rewrite EIN; exact HGI |]. split; [exact HLI' |]. rewrite ENI.
      destruct (PublicWriteFrameAU.w0_self_blkA gz_defrep gz_infrep _ p g (LB ++ LBL) m Hrep HIH2) as (ks & HKS & HINS & HKA & HKZ).
      assert (INKS : In (GzCallAU.to_ablockS ks) (blocksA LB LBL FK)).
      { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact HINS. }
      apply (DrvAgree.rw_cells_magree psegsAUS (fun a => p + 136 <= a < p + 144) m1 m2 _ _); [| exact HCI |].
      - intros a RA Ha.
        apply (K_CL _ _ _ m1 m2 a AP1 RA).
        + apply (K_CH _ _ a ks INKS). clear - Ha HKA HKZ. lia.
        + intros [HX | HXS].
          * unfold GzOpenSAU.gz_error_xA in HX.
            destruct HX as [HX | [HX | (b0 & HF & (b1 & k0 & HB1 & HK0 & HR0))]];
              [clear - Ha HX; lia | clear - Ha HX; lia |].
            destruct HB1 as [-> | []].
            destruct (PublicWriteFrameAU.w0_freed_inA g b1 HF ND0') as (INB & NS).
            destruct (HIN0 b1 INB) as (k2 & Hk2 & Hin2). rewrite HK0 in Hk2. injection Hk2 as <-.
            assert (EKS : k0 = ks).
            { apply (K_BEQ AL RNG _ _ m k0 ks a AH0); [| exact INKS | exact HR0 | clear - Ha HKA HKZ; lia].
              unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hin2. }
            subst k0. apply NS.
            exact (INJ0 b1 (gz_self g) ks ks INB ltac:(unfold gz_blks; left; reflexivity) HK0 HKS eq_refl).
          * apply (K_OXS AL RNG _ _ m (GzCallAU.to_ablockS ks) a AH0 INKS); [| exact HXS].
            change (LibBlkMapA.ab3_addr ks <= a < LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks).
            clear - Ha HKA HKZ. lia.
      - intros a Ha. cbn in Ha. clear - Ha. lia.
  Qed.
End GzErrWhinvA.
