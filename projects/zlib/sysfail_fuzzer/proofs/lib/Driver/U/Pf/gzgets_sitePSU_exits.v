(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS GzGetsM GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP GzReadPW2 ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadSUW GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit gzgets_sitePSU_facts gzgets_sitePSU_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_modelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memchr F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require gzgets_siteP_runWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadFrameHU RMalloc_ifaceP WriteKitP ReadKitP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysWalkP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU GzArmCallSU gzgets_sitePSU_loop gzgets_sitePSU_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).

Section Exits.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables (F : actxSU) (c : vmc) (LA : list block) (p len : Z).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
   
  Variables (d0 : DS) (st0 : PState) (m0 : mem) (LBL0 : list block) (g0 : gzst).
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
  Hypothesis AOK : suactx_ok F.
  Hypothesis LEN : 1 <= len <= 32769.
   
  Hypothesis AG_io : forall d st m m' LBL g lo hi,
    AG d st m LBL g -> SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' -> AG d st m' LBL g.
   
  Hypothesis AGC : forall d st m LBL g fc,
    AG d st m LBL g -> frm0 fc ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (wz (ac_sp F - SU_DS_FRAME)) (wz RATP) (ac_lb F ++ LA) LBL0
      (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 a \/ (SU_SC_IO <= a < SU_SC_IO + 32769))
      (ac_lo F) m0 st d m LBL fc (ac_ab F)
    /\ GzCallP.gz_lkeep LibBlkMap.bmap d0 d LBL0 LBL
    /\ (forall b0, In b0 (gz_blks g0) -> In b0 (gz_blks g) ->
          LibBlkMap.bmap (d_blocks d) LBL b0 = LibBlkMap.bmap (d_blocks d0) LBL0 b0)
    /\ (forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a ->
          GzStateP.gzfp (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 a \/ ~ GzCallP.gz_in_blks ((ac_lb F ++ LA) ++ LBL0) a)
    /\ GzArmCallSU.zlift_exitU d0 d /\ ps_so st = ps_so st0
    /\ d_alloc_n d0 <= d_alloc_n d < 2^31
    /\ gz_mode g0 = GZ_READ /\ gz_self g = gz_self g0.

  #[local] Abbreviation SPD := (ac_sp F - SU_DS_FRAME).
  #[local] Abbreviation SP := (ac_sp F - SU_DS_FRAME + -96).
  #[local] Abbreviation POST := (gzgets_sitePSU_close.QNL F d0 st0 m0 c LA LBL0 p g0 len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  #[local] Abbreviation LI0 := (gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG m0).

   
  Lemma heap_out_img : forall st m L a, RHEAP st (ac_lb F ++ LA ++ L) m -> in_block L a ->
    a + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= a.
  Proof using.
    intros st m L a HP (k & Hk & Hr).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk)) as (_ & _ & _ & R4 & R5).
    lia.
  Qed.

  Theorem gzs_ex_null : forall g d st m LBL fc (FR : bvmap 5 word) (y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 x5 x6 x7 : word),
    LI0 [] g d st m LBL fc ->
    POST ((None, g), d) st
      (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m (seg_rom psegsUS)).
  Proof using LEN AGC.
    intros g d st m LBL fc FR y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 x5 x6 x7 HLI.
    destruct HLI as (NL & LBR & NDB & IDS & FRC & LOCK & GREP & GIH & MR & HI & CP0 & LOW & BND & F2S & (junk & IOC) & ACC0 & FB
                     & FRM & WQ & SZ0 & HAG).
    destruct (AGC d st m LBL g fc HAG FRM) as (CP & LK & BMK & FPK & ZX & SO & TK & GM & GS).
    apply (HStoreKitSU.rw_cells_split37U m SU_SC_IO [CB (length (@nil Z)) (to_bytes [])]) in IOC as [_ IO2].
    cbn [cells_size csize length Nat.add Z.of_nat] in IO2. rewrite Z.add_0_r in IO2.
    unfold gzgets_sitePSU_close.QNL. cbv beta iota.
    exists x5, x6, x7, (wz 0), y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m, junk, LBL.
    split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|]. split; [exact CP|].
    split; [exact LK|]. split; [exact BMK|]. split; [exact FPK|]. split; [exact GREP|]. split; [exact GIH|].
    split; [intros _; exact (conj (proj1 (proj1 HI)) (conj WQ (conj (proj2 (proj2 (proj2 HI))) (conj (proj1 (proj2 HI)) CP0))))|].
    split; [intros MW; rewrite MR in MW; unfold GZ_READ, GZ_WRITE in MW; discriminate MW|].
    split; [rewrite MR; symmetry; exact GM|]. split; [exact GS|]. split; [exact IO2|].
    split; [intros a Ha; apply (ACC0 eq_refl a); lia|].
    split; [exact ZX|]. split; [exact SO| exact TK].
  Qed.

  Theorem gzs_ex_some : forall acc g d st m LBL fc (FR : bvmap 5 word) (y1 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26
                                                     y28 y29 y30 y31 x5 x6 x7 : word),
    LI0 acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 ->
    ((0 < length acc)%nat \/ len < 2) ->
    evt psegsUS (POST ((Some (acc ++ [0]), g), d) st)
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz SU_SC_IO) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 (wz (SU_SC_IO + Z.of_nat (length acc))) y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_sitePSU_walk.U_GG_1C8) fc None m (seg_rom psegsUS)).
  Proof using AOK LEN AG_io AGC.
    intros acc g d st m LBL fc FR y1 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y22 y23 y24 y25 y26 y28 y29 y30 y31
      x5 x6 x7 HLI LACC _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    destruct HLI as (NL & LBR & NDB & IDS & FRC & LOCK & GREP & GIH & MR & HI & CP0 & LOW & BND & F2S & (junk & IOC) & ACC0 & FB
                     & FRM & WQ & SZ0 & HAG).
    pose proof NL as (V0 & REL0 & WF0 & CH0 & SCR0 & HP0 & BRK0 & AEF0 & SO0 & PAY0 & CFG0 & IB10 & IB20 & IB30 & ERR0
                      & UP0 & UR0 & SYS0 & SB0 & MEMI0 & ST0 & AUX0 & RU0).
    set (n := length acc) in *.
    assert (LTB : length (to_bytes acc) = n) by (unfold to_bytes; rewrite length_map; reflexivity).
    apply (HStoreKitSU.rw_cells_split37U m SU_SC_IO [CB n (to_bytes acc)]) in IOC as [IO1 IO2].
    cbn [cells_size csize Nat.add] in IO2. rewrite Nat.add_0_r in IO2.
    change 32769%nat with (Z.to_nat 32769) in IO2.
    assert (JL : (1 <= Z.to_nat 32769 - n)%nat) by lia.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.WriteKitP.rw_cells_CB_split2 psegsUS m _ (Z.to_nat 32769 - n) junk 1 JL IO2) as (IOB & IOR).
    set (cur := SU_SC_IO + Z.of_nat n) in *.
    destruct (firstn 1 junk) as [|b [|b2 r2]] eqn:EJ.
    { exfalso. destruct IOB as [[[W0 _] _] _]. cbn in W0. discriminate W0. }
    2: { exfalso. destruct IOB as [[[W0 _] _] _]. cbn in W0. discriminate W0. }
    assert (SCA : AddrUS.img_lo <= SU_SC_IO /\ SU_SC_IO + 32769 <= AddrUS.img_hi) by (unfold SU_SC_IO; lia).
    eapply (gzgets_sitePSU_walk.gzw9_1c8 _ SPD cur b m FR fc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26).
    - unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU, ATOP_MIN in *. lia.
    - exact MEMI0.
    - lia.
    - lia.
    - left. unfold SU_DS_FRAME, ARM_STACK_SU in *. lia.
    - exact FRC.
    - exact IOB.
    - intros m' MU WM MI' NUL FR'.
      apply evt_done.
      assert (OUT : forall a, a < cur \/ cur + 1 <= a -> 0 <= a < 2^64 -> m' (wa a) = m (wa a)).
      { intros a Ha Ha2. apply MU. rewrite wa_unsigned by lia. clear - Ha. cbn [outside]. split; [lia| exact I]. }
      assert (HAG' : AG d st m' LBL g) by (eapply AG_io; [exact HAG | | | | exact MU | exact WM]; lia).
      destruct (AGC d st m' LBL g fc HAG' FRM) as (CP & LK & BMK & FPK & ZX & SO & TK & GM & GS).
       
      assert (GREP' : GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (LibBlkMap.bmap (d_blocks d) LBL) p g).
      { refine (GzStateP.gzrep_agree psegsUS _ _ m m' _ _ p g GzReadFrameHU.gz_defrepC_heap_frame
                  GzReadFrameHU.gz_infrepC_heap_frame GREP WM (fun b0 _ => eq_refl) _).
        intros a Ha.
        assert (IB : in_block LBL a).
        { destruct Ha as [Ha|(bx & k & _ & _ & Hk & Hr)].
          - destruct GREP as (pa & ma' & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                              (k & Hk & HA & Hn) & _).
            exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr]. }
        pose proof (heap_out_img _ _ _ _ HP0 IB) as HO.
        destruct IB as (k & Hk & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP0
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact Hk)) as (R1 & _ & _ & R4 & R5).
        pose proof ATOP_hi as AH. apply OUT; [unfold cur; lia| lia]. }
       
      assert (IO1' : rw_cells psegsUS m' SU_SC_IO [CB n (to_bytes acc)]).
      { eapply rw_cells_transport; [exact IO1 | exact MU | exact WM |]. cbn [disjoint_from cells_size csize]. split; [lia | exact I]. }
      assert (IOR' : rw_cells psegsUS m' (cur + Z.of_nat 1) [CB (Z.to_nat 32769 - n - 1) (skipn 1 junk)]).
      { eapply rw_cells_transport; [exact IOR | exact MU | exact WM |]. cbn [disjoint_from cells_size csize]. split; [lia | exact I]. }
      assert (NULB : rw_cells psegsUS m' cur [CB 1 [Z_to_bv 8 0]]).
      { refine (SysWalkP.rw_cells_same_bytes psegsUS m' cur _ _ _ _ _ NUL); [cbn; tauto | reflexivity | reflexivity]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.WriteKitP.rw_cells_CB_merge2 psegsUS m' SU_SC_IO n 1 _ _ IO1' NULB) as IOA.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.WriteKitP.rw_cells_CB_merge2 psegsUS m' SU_SC_IO (n + 1) (Z.to_nat 32769 - n - 1) _ _ IOA
                    ltac:(replace (SU_SC_IO + Z.of_nat (n + 1)) with (cur + Z.of_nat 1) by lia; exact IOR')) as IOALL.
      replace (n + 1 + (Z.to_nat 32769 - n - 1))%nat with (Z.to_nat 32769) in IOALL by lia.
      unfold gzgets_sitePSU_close.QNL. cbv beta iota.
      do 15 eexists. exists FR, fc, m', ((to_bytes acc ++ [Z_to_bv 8 0]) ++ skipn 1 junk), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|]. split; [exact CP|].
      split; [exact LK|]. split; [exact BMK|]. split; [exact FPK|]. split; [exact GREP'|]. split; [exact GIH|].
      split; [intros _; exact (conj (proj1 (proj1 HI)) (conj WQ (conj (proj2 (proj2 (proj2 HI))) (conj (proj1 (proj2 HI)) CP0))))|].
      split; [intros MW; rewrite MR in MW; unfold GZ_READ, GZ_WRITE in MW; discriminate MW|].
      split; [rewrite MR; symmetry; exact GM|]. split; [exact GS|]. split; [exact IOALL|].
      split.
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ReadKitP.rw_CB_bytes_at _ _ _ _ _ IOA) as BA.
        unfold to_bytes in BA |- *. rewrite map_app. exact BA. }
      split; [exact ZX|]. split; [exact SO| exact TK].
  Qed.
End Exits.
