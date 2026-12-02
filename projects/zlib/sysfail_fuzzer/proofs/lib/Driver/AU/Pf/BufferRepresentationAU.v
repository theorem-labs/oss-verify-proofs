(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzBufferWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg GzCallAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzRepsCKeepAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation footprint := ExecF.footprint.
#[local] Abbreviation rng := ExecF.rng.
#[local] Abbreviation gd := GzRepsCAU.gz_defrepCA.
#[local] Abbreviation gi := GzRepsCAU.gz_infrepCA.
#[local] Abbreviation rh := GzRhinvCAU.gz_rhinvCA.
#[local] Abbreviation wh := (GzCallAU.gz_whinvA psegsAUS).

Lemma store_cell (segs : list Segment) m m' a pre c c' post W :
  rw_cells segs m a (pre ++ c :: post) -> munch W m m' -> wmono segs m m' ->
  disjoint_from W a (Z.of_nat (cells_size pre)) ->
  disjoint_from W (a + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) (Z.of_nat (cells_size post)) ->
  rw_cells segs m' (a + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
  rw_cells segs m' a (pre ++ c' :: post).
Proof.
  intros OLD MU WM LEFT RIGHT NEW SZ.
  apply rw_cells_app in OLD as [PRE POST]. change (c :: post) with ([c] ++ post) in POST.
  apply rw_cells_app in POST as [_ POST]. cbn [cells_size] in POST. rewrite Nat.add_0_r in POST.
  apply rw_cells_app. split; [eapply rw_cells_transport; eassumption|].
  change (c' :: post) with ([c'] ++ post). apply rw_cells_app. split; [exact NEW|].
  cbn [cells_size]. rewrite Nat.add_0_r, SZ. eapply rw_cells_transport; eassumption.
Qed.
Section Handle.
  Context {rc : runConstT}.
  Lemma buffer_keep : forall (m m' : mem) (Lm : N -> option ablk3) p g (LBs : list ablk3) lo sp,
    munch [(p + 44, p + 48); (sp - 16, sp)] m m' ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo <= sp - 16 ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm p g LBs lo sp MU HIH HB Hap RV HP0 HPB LOA LO48.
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
      cbn [outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
        cbn [outside]. repeat split; try exact I; lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. repeat split; try exact I; lia.
    - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.


  Lemma set_want (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (v lo sp : Z) (LB : list ablk3) :
    GzLeafStateAU.gz_handle_invA gd gi rh wh m L p g ->
    GzStateBlkA.gz_in_heapA L g LB ->
    (forall k, In k LB -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo <= sp - 16 -> gz_size g = 0 -> 8 <= v <= 65536 ->
    munch [(p + 44,p + 48); (sp - 16,sp)] m m' -> wmono psegsAUS m m' ->
    rw_cells psegsAUS m' (p + 44) [GzStateP.c4 v] ->
    GzLeafStateAU.gz_handle_invA gd gi rh wh m' L p (gz_set_want v g).
  Proof.
    intros (REP & RINV & WINV) HEAP HB PR PH LOT ST SZ VR MU WM HW.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap & BLK).
    split.
    { eapply (GzLeafKeepAU.gzrepA_rebuild_dropK gd gi m m' L L p g (gz_set_want v g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  GzRepsCKeepAU.gz_defrepCA_keepA GzRepsCKeepAU.gz_infrepCA_keepA REP).
      - unfold GzStateRebuildP.gz_same_blocks. repeat split; first [left; reflexivity|reflexivity].
      - intros; reflexivity.
      - exact Hrest.
      - assert (HV : gz_u32 v) by (unfold gz_u32; lia).
        revert Hr HV. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto.
      - exact Hb.
      - exact Hm.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - apply GzLeafKeepAU.gz_wkeepA_of_wmono. exact WM.
      - apply (buffer_keep m m' L p g LB lo sp MU HEAP HB Hap (proj2 (proj2 BLK)) PR PH LOT ST).
      - change (GzStateP.gz_cells (gz_set_want v g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (firstn 8 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
              ++ GzStateP.c4 v :: skipn 9 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
      change (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with (firstn 8 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
              ++ GzStateP.c4 (gz_want g) :: skipn 9 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
        in Hc.
      eapply (store_cell psegsAUS); [exact Hc | exact MU | exact WM | | | exact HW | reflexivity].
        + cbn [firstn GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ
             disjoint_from]. repeat split; try exact I; lia.
        + cbn [skipn firstn GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat
             Pos.succ disjoint_from]. repeat split; try exact I; lia. }

    split.
    - intros M. destruct (RINV M) as (RH & WQ & UI & WB & COPY).
      split; [apply GzBufferWantS.gz_rhinv_set_want; assumption|].
      exact (conj WQ (conj UI (conj WB COPY))).
    - intros M. destruct (WINV M) as (HAVE & WOK & PTR).
      split; [exact HAVE|]. split; [apply GzBufferWantS.gz_wokw_set_want; assumption|].
      intros NS. exfalso. apply NS. exact SZ.
  Qed.
End Handle.
