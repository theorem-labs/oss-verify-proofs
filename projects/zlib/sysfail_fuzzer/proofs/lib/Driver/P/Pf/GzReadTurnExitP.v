(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 RMalloc_iface
  GzZrC0 GzZrC1 GzStateRebuildP GzReadFrameP AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadBridgeP GzReadLen0P GzReadLoopInvP
  GzReadLoopInv1bP GzReadEofMsgP GzReadErrStepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

 
 
Lemma rx_past_no : forall (lenl eof : Z) (g : gzst), lenl = 0 \/ eof = 0 ->
  (if negb (lenl =? 0) && negb (eof =? 0) then gz_set_past 1 g else g) = g.
Proof.
  intros lenl eof g [H|H]; rewrite H; cbn [Z.eqb negb andb]; [reflexivity|].
  rewrite Bool.andb_false_r. reflexivity.
Qed.
Lemma rx_past_yes : forall (lenl eof : Z) (g : gzst), lenl <> 0 -> eof <> 0 ->
  (if negb (lenl =? 0) && negb (eof =? 0) then gz_set_past 1 g else g) = gz_set_past 1 g.
Proof. intros lenl eof g H1 H2. apply Z.eqb_neq in H1, H2. rewrite H1, H2. reflexivity. Qed.

 
Lemma rx_rhinv_set_past : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_past 1 g).
Proof.
  intros g H. unfold GzReadM.gz_rhinv in H.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj _
            (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
  right. reflexivity.
Qed.

 
Lemma rx_ranges_set_past : forall g, gz_ranges g -> gz_ranges (gz_set_past 1 g).
Proof.
  intros g H. unfold gz_ranges in H.
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & R22 & R23).
  assert (Hv : gz_s32 1) by (unfold gz_s32; lia).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11 (conj R12
           (conj Hv (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21
           (conj (GzBytesS.gz_bytes_ok_set_past 1 g R22) R23)))))))))))))))))))))).
Qed.

 
Lemma rx_ret_exit : ret_pc (Z_to_bv 64 GzReadSegP.PC_GRD_EXIT) = Z_to_bv 64 GzReadSegP.PC_GRD_EXIT.
Proof. apply ret_pc_even; [unfold GzReadSegP.PC_GRD_EXIT; lia | reflexivity]. Qed.

Lemma rx_in_tl : forall (A : Type) (l : list A) (x : A), In x (tl l) -> In x l.
Proof. intros A l x H. destruct l as [|y l]; [exact H | right; exact H]. Qed.

Section ReadExit.
  Context {rc : runConstT}.
  

  Variable Dr : Z.
  Variables (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.

  #[local] Abbreviation INVR := (GzReadLoopInvP.INVR (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation INVK := (GzReadLoopInvP.INVK (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).

   
  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
   
  Hypothesis H_STORE : GzReadLoopInvP.INV_STORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.

  

  Lemma rx_keep : forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g' : gzst)
      (acc : list Z),
    INVR m st d LBL fc g acc -> wmono PS m m' -> mem_inv PS m' -> stk PS m' lo (bv_unsigned sp) ->
    (forall x : word, bv_unsigned x < p \/ p + 136 <= bv_unsigned x -> m' x = m x) ->
    GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p g' ->
    g' = g \/ g' = gz_set_past 1 g ->
    INVR m' st d LBL fc g' acc.
  Proof using H_ENTRY H_STORE.
    intros m m' st d LBL fc g g' acc HI WM MI' ST' UQ HREP' Hg.
    destruct H_ENTRY as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _).
    destruct HI as (HK & HH & HB & HP & HBA).
    pose proof HH as HH0. destruct HH0 as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    assert (MA : DrvAgree.magree PS (fun a => a < p \/ p + 136 <= a) m m').
    { intros a Ha Hp. split; [apply UQ; rewrite wa_unsigned by lia; exact Hp | apply WM]. }
    assert (STm : stk PS m' lo (bv_unsigned sp + -112))
      by exact (proj1 (stk_split PS m' lo (bv_unsigned sp + -112) (bv_unsigned sp) ST' ltac:(lia))).
    assert (UQ8 : forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) by (intros x Hx; apply UQ; lia).
    split; [|split; [|split; [|split]]].
    - destruct Hg as [-> | ->].
      + exact (H_STORE m m' st d LBL fc g g HK HH WM MI' STm UQ8 eq_refl eq_refl).
      + exact (H_STORE m m' st d LBL fc g (gz_set_past 1 g) HK HH WM MI' STm UQ8 eq_refl eq_refl).
    - destruct Hg as [-> | ->].
      + exact (conj HREP' (conj HIH (conj HRE (conj HRW (conj HCP (conj HF2 HEA)))))).
      + exact (conj HREP' (conj HIH (conj (conj (rx_rhinv_set_past g (proj1 HRE)) (proj2 HRE))
                 (conj HRW (conj HCP (conj HF2 HEA)))))).
    - destruct HB as (HB1 & (junk & HB2) & HB3). split; [|split; [exists junk|exact HB3]].
      + unfold GzReadP.buf_bytes in *. apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MA HB1).
        cbn [cells_size csize]. intros a Ha. pose proof (E9 a) as E9a. unfold GzReadP.in_buf in E9a. lia.
      + apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MA HB2).
        cbn [cells_size csize]. intros a Ha. pose proof (E9 a) as E9a. unfold GzReadP.in_buf in E9a. lia.
    - destruct Hg as [-> | ->]; exact HP.
    - destruct Hg as [-> | ->]; exact HBA.
  Qed.

   
  Lemma gz_read_exitP :
    GzReadLoopInvP.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using H_ENTRY H_STORE.
    unfold GzReadLoopInvP.EXIT_stmt. intros acc g d st LBL fc m ms HI HMS.
    pose proof H_ENTRY as HE. destruct HE as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _).
    pose proof HI as HI0. destruct HI0 as (HK & HH & HB & HP & HBA).
    assert (HM : mem_inv PS m /\ GzCallConcP.gzc_RHEAP st (LB ++ LBL) m
                 /\ LibBlkMap.lbl_rel (DState.d_blocks d) LBL /\ stk PS m lo (bv_unsigned spk))
      by (eapply GzReadLoopInv1bP.rl1_inv_mem; exact HK).
    destruct HM as (MI & HR & _ & STK).
    assert (HFR : GzReadSegP.grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      by (eapply GzReadLoopInv1bP.rl1_inv_frame; exact HK).
    rewrite unsigned_lit in STK by lia.
    destruct HH as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    destruct HB as (_ & _ & HB3).
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & x23 & x24
                     & x25 & x26 & x27 & t3 & t4 & t5 & t6 & ->).
    pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as (HHD & HCUR).
    unfold GzReadBridgeP.rd_head in HHD.
    assert (Hrd : GzStateP.gz_rd g = true).
    { unfold GzStateP.gz_rd. rewrite (proj1 (proj1 HRE)). apply Z.eqb_refl. }
    assert (Hef : gz_eof g = 0 \/ gz_eof g = 1).
    { pose proof (proj1 HRE) as HRH. unfold GzReadM.gz_rhinv in HRH.
      destruct HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hx & _). exact Hx. }
    unfold GzReadM.GZ_RD_LEN_MAX in E6.
    set (L := Z.of_nat (length acc)) in *.
    assert (HL0 : 0 <= L) by (unfold L; lia).
    destruct (Z.eq_dec (len - L) 0) as [EL | NL]; [| destruct (Z.eq_dec (gz_eof g) 0) as [EE | NE]].
    -  
      pose proof (or_introl EL : len - L = 0 \/ gz_eof g = 0) as Hnp.
      rewrite (rx_past_no _ _ g Hnp).
      eapply evt_mono.
      { eapply (GzReadSegP.grm_exit_nopast p lo).
        - exact HFR.
        - exact STK.
        - exact E4.
        - exact E5.
        - exact HHD.
        - lia.
        - rewrite Hrd. cbn [GzStateP.pick]. exact Hnp.
        - rewrite Hrd. cbn [GzStateP.pick]. lia.
        - lia.
        - exact MI. }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                  & Ems & MU & WM & MI' & ST' & _).
      exists m'. split.
      + apply (rx_keep m m' st d LBL fc g g acc HI WM MI' ST'); [ | | left; reflexivity].
        * intros x _. exact (MU x I).
        * exact (GzStateP.gzrep_agree PS _ _ m m' (Lof d LBL) (Lof d LBL) p g GzReadFrameP.gz_defrepC_heap_frame
                   GzReadFrameP.gz_infrepC_heap_frame HREP WM (fun _ _ => eq_refl) (fun a _ => MU (wa a) I)).
      + exists F', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'. exact Ems.
    -  
      pose proof (or_intror EE : len - L = 0 \/ gz_eof g = 0) as Hnp.
      rewrite (rx_past_no _ _ g Hnp).
      eapply evt_mono.
      { eapply (GzReadSegP.grm_exit_nopast p lo).
        - exact HFR.
        - exact STK.
        - exact E4.
        - exact E5.
        - exact HHD.
        - lia.
        - rewrite Hrd. cbn [GzStateP.pick]. exact Hnp.
        - rewrite Hrd. cbn [GzStateP.pick]. lia.
        - lia.
        - exact MI. }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                  & Ems & MU & WM & MI' & ST' & _).
      exists m'. split.
      + apply (rx_keep m m' st d LBL fc g g acc HI WM MI' ST'); [ | | left; reflexivity].
        * intros x _. exact (MU x I).
        * exact (GzStateP.gzrep_agree PS _ _ m m' (Lof d LBL) (Lof d LBL) p g GzReadFrameP.gz_defrepC_heap_frame
                   GzReadFrameP.gz_infrepC_heap_frame HREP WM (fun _ _ => eq_refl) (fun a _ => MU (wa a) I)).
      + exists F', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'. exact Ems.
    -  
      rewrite (rx_past_yes _ _ g NL NE).
      eapply evt_mono.
      { eapply (GzReadSegP.grm_exit_past p lo).
        - unfold GzReadSegP.GZ_STATE_SIZE. lia.
        - exact HFR.
        - exact STK.
        - exact E4.
        - exact E5.
        - exact HHD.
        - lia.
        - rewrite Hrd. cbn [GzStateP.pick]. exact NE.
        - rewrite Hrd. cbn [GzStateP.pick]. lia.
        - lia.
        - exact MI. }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                  & Ems & MU & WM & MI' & ST' & HHD').
      pose proof (fun x : word => GzReadLen0P.rl0_munch1_word m m' p (p + 136) x MU) as UQ.
      pose proof (GzReadLen0P.rl0_magree_of_munch1 m m' p (p + 136) MU WM) as MA.
      assert (HCUR' : rw_cells PS m' (p + 136)
                        (GzReadBridgeP.zs_cur (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                           (gz_avail_in g)
                           (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
                           (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
      { apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MA HCUR). intros a Ha. right. lia. }
      pose proof (GzReadBridgeP.gz_cells_unview m' p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pad1 pad2 _
                    L1 L2 HHD' HCUR') as HC'.
      assert (HREP' : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p (gz_set_past 1 g)).
      { unfold GzReadP.rep.
        refine (GzStateRebuildP.gzrep_rebuild PS _ _ m m' (Lof d LBL) p g (gz_set_past 1 g) pa ma ia oa nx sta jk hw
                  ef rs fn ni no ao pad1 pad2 zr1 zr2 GzReadFrameP.gz_defrepC_heap_frame
                  GzReadFrameP.gz_infrepC_heap_frame HREP _ Hrest _ Hbf Hmd L1 L2 L3 L4 WM _ HC').
        - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
        - exact (rx_ranges_set_past g Hrg).
        - intros a Ha Hw. apply UQ. unfold GzStateP.gz_state_w in Hw. rewrite wa_unsigned.
          + destruct Ha as [Ha | (b0 & k & Hb & Hk & Ha)]; [lia|].
            pose proof (Hap b0 k Hb Hk). lia.
          + destruct Ha as [Ha | (b0 & k & Hb & Hk & Ha)]; [lia|].
            destruct HIH as (_ & HIN & _).
            destruct (HIN b0 (rx_in_tl _ _ _ Hb)) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk).
            pose proof (@ATOP_range rc) as AR. unfold ATOP_MAX in AR. lia. }
      exists m'. split.
      + apply (rx_keep m m' st d LBL fc g (gz_set_past 1 g) acc HI WM MI' ST' UQ HREP'). right. reflexivity.
      + exists F', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'. exact Ems.
  Qed.

  

   
  Hypothesis H_GZERR : GzReadErrStepP.GZERR_HYP (rc:=rc).
  Hypothesis H_CALLEE : GzReadLoopInvP.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BAPART : GzReadLoopInvP.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> GzReadLoopInvP.RHND LB p m d LBL g -> GzReadLoopInvP.BAPART p b len d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzZrC1.ZCPOSTC spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.
   
  Hypothesis H_CURVIEW : forall (m : mem) (ni ai no ao : Z) (zr1 zr2 : list byte),
    length zr1 = 12%nat -> length zr2 = 76%nat ->
    rw_cells PS m (p + 136) (GzReadBridgeP.zs_cur ni ai no ao zr1 zr2) ->
    exists (ti to : Z) (zp1 zp2 : list byte), rw_cells PS m (p + 136) (GzReadSegP.zs_head ni ai ti no ao to zp1 zp2).
   
  Hypothesis H_HEAP_NRO : forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
    GzCallConcP.gzc_RHEAP st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
    Mem.ro_addr PS (Z_to_bv 64 x) = false.

  Lemma gz_read_turn_eofP :
    GzReadLoopInvP.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_EOF.
  Proof using H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP H_CURVIEW H_HEAP_NRO.
    unfold GzReadLoopInvP.TURN_stmt. intros fuel _ acc g d st LBL fc m ms HI Hlen _ HTB HC HMS.
    unfold GzReadLoopInvP.TICKB in HTB.
    destruct HC as (Hh0 & Heof & Hai).
    pose proof H_ENTRY as HE. destruct HE as (E1 & E2 & E3 & E4 & E5 & E6 & _).
    pose proof HI as HI0. destruct HI0 as (HK & HH & HB & HP & HBA).
    assert (HM : mem_inv PS m /\ GzCallConcP.gzc_RHEAP st (LB ++ LBL) m
                 /\ LibBlkMap.lbl_rel (DState.d_blocks d) LBL /\ stk PS m lo (bv_unsigned spk))
      by (eapply GzReadLoopInv1bP.rl1_inv_mem; exact HK).
    destruct HM as (MI & HR & _ & _).
    destruct HH as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    destruct HB as (_ & _ & HB3).
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x25 & x26 & x27 & t3 & t4
                     & t5 & t6 & ->).
    pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as (HHD & HCUR).
    unfold GzReadBridgeP.rd_head in HHD. rewrite Hh0 in HHD. rewrite Hai in HCUR.
    destruct (H_CURVIEW m _ _ _ _ zr1 zr2 L3 L4 HCUR) as (ti & to & zp1 & zp2 & HZP).
    assert (Hrd : GzStateP.gz_rd g = true).
    { unfold GzStateP.gz_rd. rewrite (proj1 (proj1 HRE)). apply Z.eqb_refl. }
    pose proof (proj1 HRE) as HRH. unfold GzReadM.gz_rhinv in HRH.
    destruct HRH as (_ & Hhow & _ & _ & _ & _ & _ & _ & _ & Hef & _).
    unfold gz_ranges in Hrg.
    destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rerr & _).
    unfold gz_s32 in Rerr. unfold GzReadM.GZ_RD_LEN_MAX in E6. unfold LOOK, COPY, GZIP in Hhow.
    set (L := Z.of_nat (length acc)) in *.
    assert (HL0 : 0 <= L) by (unfold L; lia).
    assert (EF : (gz_eof g =? 0) = false) by (apply Z.eqb_neq; exact Heof).
    cbn [GzReadM.gz_read_loop] in HTB |- *. rewrite Hh0, Hai, EF in HTB |- *.
    cbn [Z.eqb negb andb] in HTB |- *.
    revert HTB. destruct ((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)) eqn:EE; intros HTB.
    -  
      apply andb_true_iff in EE. destruct EE as [EH EO]. apply Z.eqb_eq in EH, EO.
      eapply implM_evt.
      { eapply (GzReadSegP.grm_eof_err p).
        - rewrite EO in HHD. exact HHD.
        - exact HZP.
        - rewrite Hrd. cbn [GzStateP.pick]. exact EH.
        - rewrite Hrd. cbn [GzStateP.pick]. exact Heof.
        - rewrite Hrd. cbn [GzStateP.pick]. clear - Hef. lia.
        - clear - Hlen E6 HL0. lia. }
      intros ms' (t0' & t1' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & ->).
      eapply (GzReadErrStepP.gz_read_err_stepP (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP
                (list Z * gzst) (fun g1 _ => ZIface.sret (acc, g1)) _ 0 0 (fun g1 => gz_blks g1) (fun _ _ _ => True)
                (fun g1 _ => GzRunFacts.gz_runL_ret 0 0 ZHooksD.G0 (acc, g1) (gz_blks g1) (fun _ _ => True)
                             ltac:(lia) ltac:(lia) I)
                (fun g1 => GzRunFacts.gz_lfr_ret ZHooksD.G0 (acc, g1))
                ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) acc g d st LBL fc m).
      + exact HI.
      + cbn [In]. right. left. reflexivity.
      + apply unsigned_lit. clear - E1 E2 E4 E5. lia.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + unfold GzReadErrStepP.RES_MSG.
        assert (EA : bv_unsigned (Z_to_bv 64 GzReadSegP.GDC_MSG_EOF) = GzReadEofMsgP.rd_eof_msg_addr)
          by (vm_compute; reflexivity).
        rewrite EA.
        apply (GzReadEofMsgP.rd_eof_msg_ok GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient
                 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzReadLoopInvP.ROSTR m (LB ++ LBL) spk tp (Lof d LBL) p g MI).
        * intros i Hi. apply GzReadEofMsgP.rd_eof_range_ro. clear - Hi. lia.
        * exact HREP.
        * intros b0 k x Hk Hx.
          exact (H_HEAP_NRO st (LB ++ LBL) m k x HR (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Hk))) Hx).
      + clear. lia.
      + exact HTB.
      + intros alloc d1 st1 LBL1 fc1 m' t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F1 HI1 _.
        apply GzReadLen0P.rl0_implM with (r := (acc, gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc));
          [reflexivity|].
        apply evt_done. unfold GzReadLoopInvP.QEXIT. exists m', LBL1, fc1. split; [exact HI1|].
        rewrite rx_ret_exit.
        exists F1, (Z_to_bv 64 GzReadSegP.PC_GRD_EXIT), t0'', t1'', t2'', a0'', a1'', a2'', a3'', a4'', a5'', a6'', a7'',
          x20, (Z_to_bv 64 (-1)), (Z_to_bv 64 1), (Z_to_bv 64 4294967295), (Z_to_bv 64 11), (Z_to_bv 64 0),
          (Z_to_bv 64 (len - L)), x27, t3'', t4'', t5'', t6''.
        reflexivity.
    -  
      apply GzReadLen0P.rl0_implM with (r := (acc, g)); [reflexivity|].
      assert (Hne : gz_how g <> 2 \/ gz_err g <> 0).
      { apply andb_false_iff in EE. destruct EE as [EE|EE]; apply Z.eqb_neq in EE; [left | right]; exact EE. }
      eapply evt_mono.
      { eapply (GzReadSegP.grm_eof_skip p).
        - exact HHD.
        - exact HZP.
        - rewrite Hrd. cbn [GzStateP.pick]. exact Hne.
        - rewrite Hrd. cbn [GzStateP.pick]. clear - Hhow. lia.
        - clear - Rerr. lia.
        - rewrite Hrd. cbn [GzStateP.pick]. exact Heof.
        - rewrite Hrd. cbn [GzStateP.pick]. clear - Hef. lia.
        - clear - Hlen E6 HL0. lia. }
      intros ms' (a0' & a1' & x25' & x26' & ->).
      unfold GzReadLoopInvP.QEXIT. exists m, LBL, fc. split; [exact HI|].
      exists F', ra', t0, t1, t2, a0', a1', a2, a3, a4, a5, a6, a7, x20, (Z_to_bv 64 (-1)), (Z_to_bv 64 1),
        (Z_to_bv 64 4294967295), (Z_to_bv 64 11), x25', x26', x27, t3, t4, t5, t6.
      reflexivity.
  Qed.
End ReadExit.
