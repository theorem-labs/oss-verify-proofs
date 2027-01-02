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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC RMalloc_iface GzReadFrameHU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU GzReadLen0U GzReadLoopInvU GzReadLoopInv1bU GzReadEofMsgU GzReadErrStepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeHeadU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz := (Z_to_bv 64).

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

Lemma rx_in_tl : forall (A : Type) (l : list A) (x : A), In x (tl l) -> In x l.
Proof. intros A l x H. destruct l as [|y l]; [exact H | right; exact H]. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU.

 
Lemma rtx_swap_nth : forall (m m' : mem) (A off hi : Z) (L : list cell) (k : nat) (c c' : cell),
  rw_cells PS m A L -> nth_error L k = Some c ->
  off = A + Z.of_nat (cells_size (firstn k L)) -> hi = off + Z.of_nat (cells_size [c]) ->
  Frame.wmono PS m m' -> Frame.munch [(off, hi)] m m' ->
  rw_cells PS m' off [c'] -> cells_size [c'] = cells_size [c] ->
  rw_cells PS m' A (firstn k L ++ [c'] ++ skipn (S k) L).
Proof.
  intros m m' A off hi L k c c' H E Eo Eh WM MU H1 S1. subst off hi.
  destruct (nth_error_split L k c E) as (l1 & l2 & EL & Hl). subst L k.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in *.
  replace (skipn (S (length l1)) (l1 ++ c :: l2)) with l2
    by (rewrite skipn_app, skipn_all2 by lia; replace (S (length l1) - length l1)%nat with 1%nat by lia; reflexivity).
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [H1a H2a].
  change (c :: l2) with ([c] ++ l2) in H2a.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H2a) as [_ H3a].
  apply GzReadBridgeU.rw_cells_join2.
  - apply (Frame.rw_cells_transport _ _ m m' _ _ H1a MU WM). cbn [Frame.disjoint_from]. split; [left; lia | exact I].
  - apply GzReadBridgeU.rw_cells_join2; [exact H1 |]. rewrite S1.
    apply (Frame.rw_cells_transport _ _ m m' _ _ H3a MU WM). cbn [Frame.disjoint_from]. split; [right; lia | exact I].
Qed.

Lemma rtx_ret_224 : ret_pc (wz GzReadWalkU.GR_224) = wz GzReadWalkU.GR_224.
Proof.
  apply ret_pc_even; [unfold GzReadWalkU.GR_224; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

Section ReadExit.
  Context {rc : runConstT}.

  Variable Dr : Z.
  Variables (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.

  #[local] Abbreviation INVR := (GzReadLoopInvU.INVR (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVK := (GzReadLoopInvU.INVK (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).

  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.

  Hypothesis H_STORE : GzReadLoopInvU.INV_STORE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                         s0 s1 s2 s3 s4 s5 s6 m1.

  Lemma rx_keep : forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g' : gzst)
      (acc : list Z),
    INVR m st d LBL fc g acc -> wmono PS m m' -> mem_inv PS m' -> stk PS m' lo (bv_unsigned sp) ->
    (forall x : word, bv_unsigned x < p \/ p + 136 <= bv_unsigned x -> m' x = m x) ->
    GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p g' ->
    g' = g \/ g' = gz_set_past 1 g ->
    INVR m' st d LBL fc g' acc.
  Proof using H_ENTRY H_STORE.
    intros m m' st d LBL fc g g' acc HI WM MI' ST' UQ HREP' Hg.
    pose proof H_ENTRY as (E1 & PM8 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _).
    destruct HI as (HK & HH & HB & HP & HBA).
    pose proof HH as HH0. destruct HH0 as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    assert (MA : DrvAgree.magree PS (fun a => a < p \/ p + 136 <= a) m m').
    { intros a Ha Hp. split; [apply UQ; rewrite wa_unsigned by lia; exact Hp | apply WM]. }
    assert (STm : stk PS m' lo (bv_unsigned sp + -80))
      by exact (proj1 (stk_split PS m' lo (bv_unsigned sp + -80) (bv_unsigned sp) ST' ltac:(lia))).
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

  

  Lemma gz_read_exitU :
    GzReadLoopInvU.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Proof using H_ENTRY H_STORE.
    unfold GzReadLoopInvU.EXIT_stmt. intros acc g d st LBL fc m ms HI HMS.
    pose proof H_ENTRY as (E1 & PM8 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & _).
    pose proof HI as HI0. destruct HI0 as (HK & HH & HB & HP & HBA).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (MI & HR & _ & STK).
    destruct (GzReadLoopInv1bU.rl1_inv_frame Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (j & HFR).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    rewrite (unsigned_lit (bv_unsigned sp + -80)) in STK by (clear - E1 E2 E4 SPR; lia).
    destruct HH as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    destruct HB as (_ & _ & HB3).
    pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as (HHD & HCUR).
    unfold GzReadBridgeU.rd_head in HHD.
    assert (Hrd : GzStateP.gz_rd g = true).
    { unfold GzStateP.gz_rd. rewrite (proj1 (proj1 HRE)). apply Z.eqb_refl. }
    assert (Hef : gz_eof g = 0 \/ gz_eof g = 1).
    { pose proof (proj1 HRE) as HRH. unfold GzReadM.gz_rhinv in HRH.
      destruct HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hx & _). exact Hx. }
    unfold GzReadM.GZ_RD_LEN_MAX in E6.
    set (L := Z.of_nat (length acc)) in *.
    assert (HL0 : 0 <= L) by (unfold L; lia).
    pose proof HHD as HEOFC. apply GzReadBridgeHeadU.gzh_eof in HEOFC. rewrite Hrd in HEOFC.
    cbn [GzStateP.pick] in HEOFC.
    pose proof HHD as HPSTC. apply GzReadBridgeHeadU.gzh_past in HPSTC.
    assert (LOSP : lo <= bv_unsigned sp + -80) by (clear - E4; lia).
    match goal with |- evt _ ?Q _ => set (POST := Q) end.

     
    assert (C0 : forall (F' : bvmap 5 word) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6 : word),
      len - L <> 0 ->
      evt PS POST (MS (mkR ra' (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz p) (wz L) a0 a1 a2 a3 a4 a5 a6 a7
                           (wz (len - L)) (wz (b + L)) x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F' (wz GzReadWalkU.GR_1c0) fc None m (seg_rom PS))).
    { intros F' ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6 NL.
      destruct (Z.eq_dec (gz_eof g) 0) as [EE | NE].
      - apply (GzReadWalkU.gr_1c0z _ p); [clear - E1; lia | clear - E2 E4 SPR; lia | rewrite EE in HEOFC; exact HEOFC |].
        apply (GzReadWalkU.gr_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 m F' fc);
          [exact MI | exact STK | exact LOSP | exact HFR |].
        intros ST'. apply Exec.evt_done. subst POST. cbv beta. exists m.
        rewrite (rx_past_no _ _ g (or_intror EE)). split; [exact HI|].
        unfold GzReadLoopInvU.RETMS. exists F', t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
        rewrite Z_to_bv_bv_unsigned. reflexivity.
      - apply (GzReadWalkU.gr_1c0e _ p (gz_eof g) (Z_to_bv 64 (gz_past g)));
          [clear - E1; lia | clear - E2 E4 SPR; lia | clear - Hef; lia | exact NE | exact MI | exact HEOFC
          | exact HPSTC |].
        intros m' MU WM MI' HP1.
        assert (HFR' : rw_cells PS m' (bv_unsigned sp + -80)
                         [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (Frame.rw_cells_transport _ _ m m' _ _ HFR MU WM). cbn [Frame.disjoint_from cells_size csize].
          split; [right; clear - E2 E4; lia | exact I]. }
        assert (STK' : stk PS m' lo (bv_unsigned sp + -80)).
        { eapply Frame.stk_transport; [exact STK | exact MU | exact WM |].
          intros x Hx. left. cbn [Frame.outside]. split; [clear - Hx E2; lia | exact I]. }
        apply (GzReadWalkU.gr_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 m' F' fc);
          [exact MI' | exact STK' | exact LOSP | exact HFR' |].
        intros ST'. apply Exec.evt_done. subst POST. cbv beta. exists m'.
        rewrite (rx_past_yes _ _ g NL NE). split.
        + pose proof (fun x : word => GzReadLen0U.rl0_munch1_word m m' (p + 92) (p + 96) x MU) as UQ0.
          assert (UQ : forall x : word, bv_unsigned x < p \/ p + 136 <= bv_unsigned x -> m' x = m x)
            by (intros x Hx; apply UQ0; clear - Hx; lia).
          pose proof (GzReadLen0U.rl0_magree_of_munch1 m m' (p + 92) (p + 96) MU WM) as MA.
          assert (HCUR' : rw_cells PS m' (p + 136)
                            (GzReadBridgeU.zs_cur (if gz_avail_in g =? 0 then ni
                                                   else GzStateP.gz_ptr_val ia (gz_next_in g))
                               (gz_avail_in g)
                               (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no)
                               (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao) zr1 zr2)).
          { apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MA HCUR). intros a Ha. right. clear - Ha. lia. }
          match type of HHD with
          | rw_cells _ _ _ (RehostTac.gz_head ?h ?n ?po ?mo ?fd ?pa ?sz ?wa ?ia ?oa ?di ?hw ?st ?ef ?pt ?lv ?sg ?rs ?sk
                              ?se ?er ?ms ?p0 ?p1) =>
              assert (HHD' : rw_cells PS m' p (RehostTac.gz_head h n po mo fd pa sz wa ia oa di hw st ef 1 lv sg rs sk
                                                 se er ms p0 p1))
          end.
          { exact (rtx_swap_nth m m' p (p + 92) (p + 96) _ 17 _ (C4 (Z_to_bv 64 1)) HHD eq_refl
                     ltac:(unfold RehostTac.gz_head; cbn [firstn cells_size csize]; clear; lia)
                     ltac:(cbn [cells_size csize]; clear; lia) WM MU HP1 eq_refl). }
          pose proof (GzReadBridgeU.gz_cells_unview m' p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pad1 pad2 _
                        L1 L2 HHD' HCUR') as HC'.
          assert (HREP' : GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (Lof d LBL) p (gz_set_past 1 g)).
          { unfold GzReadP.rep.
            refine (GzStateRebuildP.gzrep_rebuild PS _ _ m m' (Lof d LBL) p g (gz_set_past 1 g) pa ma ia oa nx sta jk
                      hw ef rs fn ni no ao pad1 pad2 zr1 zr2 GzReadFrameHU.gz_defrepC_heap_frame
                      GzReadFrameHU.gz_infrepC_heap_frame HREP _ Hrest _ Hbf Hmd L1 L2 L3 L4 WM _ HC').
            - unfold GzStateRebuildP.gz_same_blocks. repeat split. left. reflexivity.
            - exact (rx_ranges_set_past g Hrg).
            - intros a Ha Hw. apply UQ. unfold GzStateP.gz_state_w in Hw. rewrite wa_unsigned.
              + destruct Ha as [Ha | (b0 & k & Hb & Hk & Ha)]; [clear - Ha Hw; lia|].
                pose proof (Hap b0 k Hb Hk). lia.
              + destruct Ha as [Ha | (b0 & k & Hb & Hk & Ha)]; [clear - Ha E1 E2 E4 SPR; lia|].
                destruct HIH as (_ & HIN & _).
                destruct (HIN b0 (rx_in_tl _ _ _ Hb)) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk).
                pose proof (@ATOP_range rc) as AR. unfold ATOP_MAX in AR. clear - HA0 HBk AR Ha. lia. }
          exact (rx_keep m m' st d LBL fc g (gz_set_past 1 g) acc HI WM MI' ST' UQ HREP' (or_intror eq_refl)).
        + unfold GzReadLoopInvU.RETMS. exists F', t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
          rewrite Z_to_bv_bv_unsigned. reflexivity. }

    destruct HMS as [HMS | (HPOS & HMS)].
    - destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & t3 & t4
                       & t5 & t6 & ->).
      destruct (Z.eq_dec (len - L) 0) as [EL | NL].
      + rewrite EL. apply GzReadWalkU.gr_1bcz.
        apply (GzReadWalkU.gr_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 m F' fc);
          [exact MI | exact STK | exact LOSP | exact HFR |].
        intros ST'. apply Exec.evt_done. subst POST. cbv beta. exists m.
        rewrite (rx_past_no _ _ g (or_introl EL)). split; [exact HI|].
        unfold GzReadLoopInvU.RETMS. exists F', t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6.
        rewrite Z_to_bv_bv_unsigned. reflexivity.
      + apply (GzReadWalkU.gr_1bcn _ (len - L)); [clear - NL HB3 E6; lia |].
        exact (C0 F' ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6 NL).
    - destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & t3 & t4
                       & t5 & t6 & ->).
      exact (C0 F' ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 t3 t4 t5 t6 ltac:(clear - HPOS; lia)).
  Qed.

  Hypothesis H_NSTORE : @GzReadLoopInvU.INV_NSTORE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_GZERR : GzReadLoopInvU.GZERR_HYP_U (rc:=rc) GzReadLoopInvU.ROSTR.
  Hypothesis H_CALLEE : GzReadLoopInvU.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BAPART : GzReadLoopInvU.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> GzReadLoopInvU.RHND LB p m d LBL g -> GzReadLoopInvU.BAPART p b len d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzReadLoopInvU.ZCPOSTCU spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.
  Hypothesis H_HEAP_NRO : forall (st : PState) (LBs : list block) (m : mem) (k : block) (x : Z),
    GzCallConcU.gzc_RHEAPU st LBs m -> In k LBs -> blk_addr k <= x < blk_addr k + blk_size k ->
    Mem.ro_addr PS (Z_to_bv 64 x) = false.

  

  Lemma gz_read_turn_eofU :
    GzReadLoopInvU.TURN_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvU.C_EOF.
  Proof using H_ENTRY H_NSTORE H_GZERR H_CALLEE H_BAPART H_BUFKEEP H_HEAP_NRO.
    unfold GzReadLoopInvU.TURN_stmt. intros fuel _ acc g d st LBL fc m ms HI Hlen _ HTB HC HMS.
    unfold GzReadLoopInvU.TICKB in HTB.
    destruct HC as (Hh0 & Heof & Hai).
    pose proof H_ENTRY as (E1 & PM8 & E2 & E3 & E4 & E5 & E6 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    unfold GzReadM.GZ_RD_LEN_MAX in E6.
    set (L := Z.of_nat (length acc)) in *.
    assert (HL0 : 0 <= L) by (unfold L; lia).
    pose proof HI as (HK & _ & (_ & _ & HB3) & _).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (MI & _ & _ & _).
    destruct (GzReadLen0U.rtu_ncell_inv Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m st d LBL fc g HK) as (w12 & N12).
     
    assert (HHV0 : rw_cells PS m p [C4 (wz 0)]).
    { pose proof HI as (_ & (HREPm & _) & _).
      unfold GzReadP.rep, GzStateP.gzrep in HREPm.
      destruct HREPm as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & _).
      destruct (GzReadBridgeU.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
        as (HHD & _).
      unfold GzReadBridgeU.rd_head in HHD. rewrite Hh0 in HHD.
      apply GzReadBridgeHeadU.gzh_have in HHD. rewrite Z.add_0_r in HHD. exact HHD. }
     
    assert (EF : (gz_eof g =? 0) = false) by (apply Z.eqb_neq; exact Heof).
    cbn [GzReadM.gz_read_loop] in HTB |- *. rewrite Hh0, Hai, EF in HTB |- *.
    cbn [Z.eqb negb andb] in HTB |- *.
    destruct HMS as (F' & ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    eapply implM_evt; [| intros ms1 H1; exact H1].
     
    apply (GzReadWalkU.gr_64a _ (len - L)); [clear - Hlen E6 HL0; lia|].
    apply (GzReadWalkU.gr_70z _ p (bv_unsigned sp + -80) (len - L) w12);
      [clear - E1; lia | clear - E2 E4 SPR; lia | clear - E1 E2 E4; lia | clear - SPR; lia | clear - E2 E4; lia
      | clear - Hlen E6 HL0; lia | exact MI | exact HHV0 | exact N12 |].
    intros m' MU WM MI' NC.
    replace (bv_unsigned sp + -80 + 12) with (bv_unsigned sp - 68) in NC by ring.
    pose proof (GzReadLen0U.rtu_nstore_invr Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1 f
                  H_ENTRY H_NSTORE m m' st d LBL fc g acc _ HI WM MI'
                  ltac:(intros x Hx; apply (GzReadLen0U.rl0_munch1_word m m' _ _ x MU); clear - Hx; lia) NC) as HI'.
    clear HI HK MI.
    pose proof HI' as (HK' & HH & _ & _ & HBA).
    destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                m' st d LBL fc g HK') as (MI1 & HR1 & _ & _).
    destruct HH as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
    destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (GzReadBridgeU.gz_cells_view m' p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
      as (HHD & HCUR).
    unfold GzReadBridgeU.rd_head in HHD.
    assert (Hrd : GzStateP.gz_rd g = true).
    { unfold GzStateP.gz_rd. rewrite (proj1 (proj1 HRE)). apply Z.eqb_refl. }
    rewrite Hrd in HHD. cbn [negb GzStateP.pick] in HHD.
    pose proof (proj1 HRE) as HRH. unfold GzReadM.gz_rhinv in HRH.
    destruct HRH as (_ & Hhow & _ & _ & _ & _ & _ & _ & _ & Hef & _).
    pose proof Hrg as Hrg0. unfold gz_ranges in Hrg0.
    destruct Hrg0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rerr & _).
    unfold gz_s32 in Rerr. unfold LOOK, COPY, GZIP in Hhow.
    pose proof HHD as HEOFC. apply GzReadBridgeHeadU.gzh_eof in HEOFC.
    pose proof HHD as HHOWC. apply GzReadBridgeHeadU.gzh_how in HHOWC.
    pose proof HHD as HERRC. apply GzReadBridgeHeadU.gzh_err in HERRC.
    assert (HAIC : rw_cells PS m' (p + 144) [C4 (wz 0)]).
    { pose proof (GzReadBridgeHeadU.rw_cells_nth _ _ _ 1 _ HCUR eq_refl) as R.
      match type of R with rw_cells _ _ ?A _ => replace A with (p + 144) in R by (cbn; clear; lia) end.
      rewrite Hai in R. exact R. }
     
    apply (GzReadWalkU.gr_12ce _ p (gz_eof g));
      [clear - E1; lia | clear - E2 E4 SPR; lia | clear - Hef; lia | exact Heof | exact HEOFC | exact HAIC |].
    destruct ((gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK)) eqn:EE.
    -  
      apply andb_true_iff in EE. destruct EE as [EH EO]. apply Z.eqb_eq in EH, EO.
      unfold GZIP in EH. rewrite EH in HHOWC. rewrite EO in HERRC.
      apply (GzReadWalkU.gr_1fcg _ p); [clear - E1; lia | clear - E2 E4 SPR; lia | exact HHOWC | exact HERRC |].
      apply Exec.evt_done.
      eapply (GzReadErrStepU.gz_read_err_stepU (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
                s0 s1 s2 s3 s4 s5 s6 m1 f H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP
                (list Z * gzst) (fun g1 _ => ZIface.sret (acc, g1)) _ 0 0 (fun g1 => gz_blks g1) (fun _ _ _ => True)
                (fun g1 _ => GzRunFacts.gz_runL_ret 0 0 ZHooksD.G0 (acc, g1) (gz_blks g1) (fun _ _ => True)
                             ltac:(lia) ltac:(lia) I)
                (fun g1 => GzRunFacts.gz_lfr_ret ZHooksD.G0 (acc, g1))
                ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) acc g d st LBL fc m').
      + exact HI'.
      + cbn [In]. right. left. reflexivity.
      + apply unsigned_lit. clear - E1 E2 E4 SPR. lia.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + unfold GzReadErrStepU.RES_MSG.
        assert (EA : bv_unsigned (Z_to_bv 64 AddrUS.a_gz_read_1) = GzReadEofMsgU.rd_eof_msg_addrU)
          by (vm_compute; reflexivity).
        rewrite EA.
        apply (GzReadEofMsgU.rd_eof_msg_okU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rclientU
                 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzReadLoopInvU.ROSTR m' (LB ++ LBL) spk tp (Lof d LBL) p g MI1).
        * intros i Hi. apply GzReadEofMsgU.rd_eof_range_roU. clear - Hi. lia.
        * exact HREP.
        * intros b0 k x Hk Hx.
          exact (H_HEAP_NRO st (LB ++ LBL) m' k x HR1 (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Hk))) Hx).
      + clear. lia.
      + exact HTB.
      + intros alloc d1 st1 LBL1 fc1 m'' t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F1
          HI1 _.
        apply GzReadLen0U.rl0_implM
          with (r := (acc, gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)); [reflexivity|].
        rewrite rtx_ret_224. apply GzReadWalkU.gr_224.
        apply Exec.evt_done. unfold GzReadLoopInvU.QEXIT. exists m'', LBL1, fc1. split; [exact HI1|].
        right. split; [exact Hlen|]. unfold GzReadLoopInvU.EXITMS1. do 20 eexists. reflexivity.
    -  
      apply andb_false_iff in EE.
      destruct (Z.eq_dec (gz_how g) 2) as [EH|EH].
      + assert (EO : gz_err g <> 0).
        { destruct EE as [EE|EE]; apply Z.eqb_neq in EE; [unfold GZIP in EE; contradiction | exact EE]. }
        rewrite EH in HHOWC.
        apply (GzReadWalkU.gr_1fce _ p (gz_err g));
          [clear - E1; lia | clear - E2 E4 SPR; lia | clear - Rerr; lia | exact EO | exact HHOWC | exact HERRC |].
        apply Exec.evt_done.
        apply GzReadLen0U.rl0_implM with (r := (acc, g)); [reflexivity|].
        apply Exec.evt_done. unfold GzReadLoopInvU.QEXIT. exists m', LBL, fc. split; [exact HI'|].
        right. split; [exact Hlen|]. unfold GzReadLoopInvU.EXITMS1. do 20 eexists. reflexivity.
      + apply (GzReadWalkU.gr_1fcn _ p (gz_how g));
          [clear - E1; lia | clear - E2 E4 SPR; lia | clear - Hhow; lia | exact EH | exact HHOWC |].
        apply Exec.evt_done.
        apply GzReadLen0U.rl0_implM with (r := (acc, g)); [reflexivity|].
        apply Exec.evt_done. unfold GzReadLoopInvU.QEXIT. exists m', LBL, fc. split; [exact HI'|].
        right. split; [exact Hlen|]. unfold GzReadLoopInvU.EXITMS1. do 20 eexists. reflexivity.
  Qed.
End ReadExit.
