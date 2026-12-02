(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS ZliftSKitP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW4U GzZrW5U GzZrC0U GzZrC0bU GzZrC2dU GzZrC2eU GzZrC2fU GzZrC2gU GzZrC2hU GzZrC4cU GzZrC5U GzZrC5dU GzZrC5fU GzZrC6hU GzZrC9hU GzZrC0dU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation DR := U.GzRepsC.gz_defrepC.
#[local] Abbreviation IR := U.GzRepsC.gz_infrepC.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Section ZeroLoop.
  Context {rc : runConstT}.
  Variables (Dc Tc A0 : Z).
  Hypothesis HCOMP : GzZrC0bU.zcomp_at5 Dc Tc.
  Hypothesis CNZ : GzZrC0U.CNZ_stmt.
  Hypothesis F2G8 : GzZrC0dU.F2G8_stmt.
  Hypothesis HA0 : A0 + Tc < 2^31.
  Hypothesis HA0p : 0 <= A0.
  Hypothesis HTc : 0 <= Tc.
  Variables (gp tp s4 s5 s6 s7 s8 s9 s10 s11 spe : word) (p : Z) (LB : list block) (lo B : Z).
  Hypothesis Hp : 0 < p.
  Hypothesis HPH : p + 248 <= 2^47.
  Variable Q : (Z * gzst) * DS -> PState -> machine_state -> Prop.
  Variable INVX : mem -> PState -> DS -> list block -> bv 32 -> gzst -> Prop.
  Hypothesis HX_mi : forall m st d LBL fc g, INVX m st d LBL fc g -> mem_inv PS m.
  Hypothesis HX_heap : forall m st d LBL fc g, INVX m st d LBL fc g -> U.RMalloc_iface.RHEAP st (LB ++ LBL) m.
  Hypothesis HX_ids : forall m st d LBL fc g, INVX m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Hypothesis HX_store : forall m m' st d LBL fc g g', INVX m st d LBL fc g -> Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x) ->
    gz_self g' = gz_self g -> gz_blks g' = gz_blks g -> INVX m' st d LBL fc g'.
  Hypothesis HX_pre : forall m st d LBL fc g ra', INVX m st d LBL fc g -> DState.d_alloc_n d + Tc < 2^31 ->
    bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE Dc Tc m st d LB LBL ra' (Z_to_bv 64 (bv_unsigned spe + -48)) tp fc lo B.
  Hypothesis HX_post : forall m st d LBL fc m' st' d' LBL' fc' gc g2, INVX m st d LBL fc gc -> GzZrC0U.ZWH m d LBL p gc ->
    GzCallP.gz_call_post PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU (Z_to_bv 64 (bv_unsigned spe + -48)) tp
      LB LBL (gzfp (Lof d LBL) p gc) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p gc) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
    GzKeepSeqP.gz_oldkeep d d' ->
    GzZrC0U.ZWH m' d' LBL' p g2 -> gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' ->
    INVX m' st' d' LBL' fc' g2.
  Hypothesis KEXIT : forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    INVX mF stF dF LBLF fcF gF -> GzZrC0U.ZWH mF dF LBLF p gF -> (r = 0 \/ r = -1) ->
    evt PS (Q ((r, gF), dF) stF)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 r) a0 a1 a2 a3 a4 a5 a6
               a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrUS.f_gz_zero + 356)) fcF None mF (seg_rom PS)).

   
  Lemma fp_agree : forall st LBL (m0 m m' : mem) (L : N -> option block) g l h,
    U.RMalloc_iface.RHEAP st (LB ++ LBL) m0 -> gz_in_heap L g LBL ->
    Frame.munch [(l, h)] m m' -> (forall a, l <= a < h -> gz_state_w p a) ->
    forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a).
  Proof.
    intros st LBL m0 m m' L g l h RH HIH MU Hin a Ha Hw.
    pose proof (@ATOP_hi rc) as AH.
    apply (GzZrC6hU.munch_agree l h m m' a MU).
    - destruct Ha as [Ha|Ha]; [lia|]. pose proof (GzZrC6hU.fp_range st LB LBL m0 L g a RH HIH Ha). lia.
    - intros Hr. exact (Hw (Hin a Hr)).
  Qed.

   
  Lemma munch_blk : forall (m m' : mem) l h, Frame.munch [(l, h)] m m' -> p <= l -> h <= p + 248 ->
    forall x : word, ~ (p <= bv_unsigned x < p + 248) -> m' x = m x.
  Proof. intros m m' l h MU Hl Hh x Hx. apply MU. cbn [outside]. split; [lia| exact I]. Qed.

  Lemma tick_end0 : forall t es, (GzRunS.gz_ntick es = 0)%nat -> GzRunFacts.gz_tick_end t es = t.
  Proof. intros t es H. unfold GzRunFacts.gz_tick_end. rewrite H. reflexivity. Qed.

  Lemma zloop : forall (f : nat) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    (Z.to_nat (gz_skip g) < f)%nat ->
    INVX m st d LBL fc g -> GzZrC0U.ZWH m d LBL p g ->
    8 <= gz_size g < 2^31 -> 0 < gz_skip g < 2^63 -> gz_avail_in g = 0 ->
    (exists b s k, gz_in g = Some (b, s) /\ Lof d LBL b = Some k
                   /\ bytes_at PS m (blk_addr k) (zbytes (firstn (Z.to_nat (gz_size g)) s))) ->
    DState.d_alloc_n d = A0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f false g) d) st Q
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1))
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (gz_skip g)) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gz_zero + 228)) fc None m (seg_rom PS)).
  Proof.
    induction f as [|f IH]; intros g m st d LBL fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
      Hf INV HW Hsz Hsk Hav ZB Ean SW; [lia|].
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct ZB as (b & s & k & Ein & Ek & HZ).
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hbuf & _).
    assert (Bf : gz_bufs g = true) by (apply GzZrC6hU.bufs_true; lia).
    destruct (Hbuf Bf) as [Hbi _]. rewrite Ein, (GzZrC6hU.live0 g Hav) in Hbi.
    destruct Hbi as ((k' & Ek' & Eka & Hkn) & _). rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (HX_mi _ _ _ _ _ _ INV) as MI.
    pose proof (HX_heap _ _ _ _ _ _ INV) as RH.
    set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
    assert (Hn : 0 < n < 2^31 /\ n <= gz_size g /\ n <= gz_skip g)
      by (unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
     
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (GzZrW5U.zero_loop_body ra' gp tp t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1)) a0 a1 a2 a3 a4 a5 a6 a7
              s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 spe _ Hp HPH ltac:(clear - Hsz; lia) Hsk Hc L1 L2 L3 L4 MI).
    cbv zeta. fold n. intros m1 MU1 WM1 MI1 Hc1.
    set (gc := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)) in *.
    assert (HWc : GzZrC0U.ZWH m1 d LBL p gc).
    { apply (GzZrC2gU.zwh_pass m m1 d LBL p g b s n pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               Hmd Hhv Hwh HIH Hrep Hrest Hr Ein (GzZrC6hU.live0 g Hav) Bf ltac:(lia) ltac:(lia) ltac:(lia));
        [| exact L1| exact L2| exact L3| exact L4| exact WM1| | exact Hc1].
      - rewrite <- Eka. apply (GzZrC6hU.bytes_prefix m _ s (Z.to_nat (gz_size g)) (Z.to_nat n) HZ). lia.
      - apply (fp_agree st LBL m m m1 (Lof d LBL) g (p + 136) (p + 148) RH HIH MU1).
        intros a Ha. unfold gz_state_w. lia. }
    assert (INV1 : INVX m1 st d LBL fc gc)
      by exact (HX_store m m1 st d LBL fc g gc INV WM1 MI1 (munch_blk m m1 _ _ MU1 ltac:(lia) ltac:(lia)) eq_refl eq_refl).
    pose proof (HX_pre m1 st d LBL fc gc (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) INV1 ltac:(rewrite Ean; lia)
                  GzZrC6hU.ra232_even) as PRE1.
    apply (GzZrC5fU.pass_seq5 CNZ F2G8 f false g d st Q _
             (GzZrC0bU.ZCPOST5 (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp
                (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 n) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11
                LB LBL lo B p m1 gc d)
             (proj1 Hwh) ltac:(lia) ltac:(lia) ltac:(lia) SW
             (proj1 (GzZrC9hU.zwh_blks _ _ _ _ _ HWc)) (proj2 (GzZrC9hU.zwh_blks _ _ _ _ _ HWc))
             (proj1 (HX_ids _ _ _ _ _ _ INV1)) (proj2 (HX_ids _ _ _ _ _ _ INV1)) ltac:(lia) ltac:(lia)).
    - exact (HCOMP (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2
               (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 n) (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p gc
               ZW_NO_FLUSH [] lo B ltac:(apply unsigned_lit; lia) eq_refl ltac:(cbv; split; discriminate) HWc
               (fun a E _ => match E with eq_refl => I end) (fun _ => eq_refl) PRE1).
    - intros r g2 ext' es d1 st1 ms1 Hcm EVO OKP Ent DRN Ean1 Esc1 Ecf1 SW1 HQ1.
      unfold GzZrC0bU.ZCPOST5, GzZrC0bU.ZWPOST5 in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK & LK & HW2 & BUFK & IBK).
      subst ms1.
      destruct Hcm as (WW2 & PERM & (Eself & Es2 & _ & Ein2 & Ek2 & _ & Ea2 & _ & _ & _ & _) & RES). cbn [snd fst] in *.
      assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1)
        by (pose proof Ent as E'; unfold GzZrC0U.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
      assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZrC5dU.kept_fresh es (DState.d_alloc_n d) (gz_blks gc) b0 ltac:(lia) ltac:(lia) EVO Hb0). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
      { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                   ltac:(lia) ltac:(lia)). lia. }
      pose proof (HX_post m1 st d LBL fc m2 st1 d1 LBL2 fc' gc g2 INV1 HWc CP BK LK OKP HW2 Eself BREL Esc1 Ecf1 AM) as INV2.
      pose proof HW2 as (Hmd2 & Hrep2 & Hhv2 & Hwh2 & HIH2).
      pose proof Hrep2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 &
                           q1 & q2 & q3 & q4 & HS2 & Hc2 & L1' & L2' & L3' & L4' & Hr2 & Hrest2 & Hb2 & Hm2 & Hap2).
      assert (Esc : gz_size gc = gz_size g) by reflexivity.
      assert (Ekc : gz_skip gc = gz_skip g) by reflexivity.
      assert (Eac : gz_avail_in gc = n) by reflexivity.
      assert (Eic : gz_in gc = gz_in g) by reflexivity.
      assert (Hr' : -2^63 <= r < 2^63) by (destruct RES as [[-> _]|[-> _]]; lia).
      pose proof (HX_mi _ _ _ _ _ _ INV2) as MI2.
      pose proof (HX_heap _ _ _ _ _ _ INV2) as RH2.
      replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_zero + 264))) with (Z_to_bv 64 (AddrUS.f_gz_zero + 264))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (ZK2 : n - gz_avail_in g2 <= gz_skip g2) by (rewrite Ek2, Ekc; rewrite Eac in Ea2; lia).
      assert (ZP2 : 0 <= gz_pos g2 /\ gz_pos g2 + (n - gz_avail_in g2) < 2^63)
        by (apply (GzZrW4U.zpos_ok g2 n Hr2 Hhv2); [rewrite Eac in Ea2; exact Ea2 | exact ZK2]).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (GzZrW5U.zero_after_comp2 (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) gp tp u0 u1 u2 (Z_to_bv 64 (-1))
                ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m2 p n r g2
                pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 spe _ Hp HPH (proj1 Hn)
                ltac:(rewrite Eac in Ea2; exact Ea2) ltac:(rewrite Ek2, Ekc; lia) Hr' Hc2 L1' L2' L3' L4' MI2
                (proj1 ZP2) (proj2 ZP2) ZK2).
      +  
        intros Hrm m3 a1' a2' a3' a4' s2' MU3 WM3 MI3 Hc3. subst r.
        set (g3 := GzZrW4U.zupd n g2) in *.
        unfold GzZrC5U.zcont. cbv zeta. rewrite (Z.eqb_refl (-1)). cbv beta iota.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 Q _)).
        apply implM_ret.
        assert (HW3 : GzZrC0U.ZWH m3 d1 LBL2 p g3).
        { apply (GzZrC2hU.zwh_zupd2 m2 m3 d1 LBL2 p g2 n pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
                   Hmd2 Hhv2 Hwh2 HIH2 Hrep2 Hrest2 Hr2 Hb2);
            [| exact L1' | exact L2' | exact L3' | exact L4' | exact WM3 | | | exact Hc3].
          - rewrite Ek2, Ekc. rewrite Eac in Ea2. lia.
          - apply (fp_agree st1 LBL2 m2 m2 m3 (Lof d1 LBL2) g2 (p + 16) (p + 120) RH2 HIH2 MU3).
            intros a Ha. unfold gz_state_w. lia.
          - intros a Ha. apply (GzZrC6hU.munch_agree (p + 16) (p + 120) m2 m3 a MU3); lia. }
        assert (INV3 : INVX m3 st1 d1 LBL2 fc' g3)
          by exact (HX_store m2 m3 st1 d1 LBL2 fc' g2 g3 INV2 WM3 MI3 (munch_blk m2 m3 _ _ MU3 ltac:(lia) ltac:(lia))
                      eq_refl eq_refl).
        assert (Hrest3 : gzrest PS DR IR m3 (Lof d1 LBL2) p g3 pa2 ma2 ia2 oa2).
        { exact (GzStateRebuildP.gzrest_munch_fp PS DR IR m2 m3 (Lof d1 LBL2) p g2 pa2 ma2 ia2 oa2
                   GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrest2 Hap2 WM3
                   (fp_agree st1 LBL2 m2 m2 m3 (Lof d1 LBL2) g2 (p + 16) (p + 120) RH2 HIH2 MU3
                      ltac:(intros a Ha; unfold gz_state_w; lia))). }
        pose proof HW3 as (Hmd3 & Hrep3 & Hhv3 & Hwh3 & HIH3).
        assert (Hr3 : gz_ranges g3).
        { pose proof Hrep3 as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 &
                               z1 & z2 & z3 & z4 & _ & _ & _ & _ & _ & _ & Hr3 & _). exact Hr3. }
        assert (Bf3 : gz_bufs g3 = true)
          by (apply GzZrC6hU.bufs_true; unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_size];
              rewrite Es2, Esc; lia).
        assert (Hb3 : gz_bufs g3 = false -> gz_in g3 = None /\ gz_out g3 = None)
          by (intros E; rewrite Bf3 in E; discriminate).
        assert (Ein3 : gz_in g3 = Some (b, s))
          by (unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_in]; rewrite Ein2, Eic; exact Ein).
        assert (Hs3 : gz_size g3 <> 0)
          by (unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2, Esc; lia).
        refine (evt_cut PS _ _ _ _ (fun ms' H' => H')).
        eapply (GzZrW4U.zero_fail (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) gp tp u0 u1 u2 (Z_to_bv 64 (-1))
                  (Z_to_bv 64 (-1)) a1' a2' a3' a4' ua5 ua6 ua7 s2' (Z_to_bv 64 (-1)) s4 s5 s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F' fc' m3 p g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 spe _
                  Hp HPH Hc3 L1' L2' L3' L4' MI3).
        intros m4 a0' MU4 WM4 MI4 Hc4.
        assert (HW4 : GzZrC0U.ZWH m4 d1 LBL2 p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))).
        { apply (GzZrC2gU.zwh_fail m3 m4 d1 LBL2 p g3 pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4 b s
                   Hmd3 Hhv3 Hwh3 HIH3 Hrep3 Hrest3 Hr3 Hb3 Hs3 Bf3 Ein3 L1' L2' L3' L4' WM4); [| exact Hc4].
          apply (fp_agree st1 LBL2 m2 m3 m4 (Lof d1 LBL2) g3 (p + 136) (p + 148) RH2 HIH3 MU4).
          intros a Ha. unfold gz_state_w. lia. }
        assert (INV4 : INVX m4 st1 d1 LBL2 fc' (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3)))
          by exact (HX_store m3 m4 st1 d1 LBL2 fc' g3 (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3)) INV3 WM4 MI4
                      (munch_blk m3 m4 _ _ MU4 ltac:(lia) ltac:(lia))
                      eq_refl eq_refl).
        exact (KEXIT (-1) _ m4 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) u0 u1 u2 a0' a1' a2' a3'
                 a4' ua5 ua6 ua7 s2' (Z_to_bv 64 (-1)) u3 u4 u5 u6 F' INV4 HW4 (or_intror eq_refl)).
      +  
        intros Hrne Hsk0 m3 a1' a2' a3' a4' s2' MU3 WM3 MI3 Hc3.
        set (g3 := GzZrW4U.zupd n g2) in *.
        unfold GzZrC5U.zcont. cbv zeta. rewrite (proj2 (Z.eqb_neq r (-1)) Hrne).
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hsk0) end.
        cbv beta iota.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 Q _)).
        apply implM_ret.
        assert (HW3 : GzZrC0U.ZWH m3 d1 LBL2 p g3).
        { apply (GzZrC2hU.zwh_zupd2 m2 m3 d1 LBL2 p g2 n pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
                   Hmd2 Hhv2 Hwh2 HIH2 Hrep2 Hrest2 Hr2 Hb2);
            [| exact L1' | exact L2' | exact L3' | exact L4' | exact WM3 | | | exact Hc3].
          - rewrite Ek2, Ekc. rewrite Eac in Ea2. lia.
          - apply (fp_agree st1 LBL2 m2 m2 m3 (Lof d1 LBL2) g2 (p + 16) (p + 120) RH2 HIH2 MU3).
            intros a Ha. unfold gz_state_w. lia.
          - intros a Ha. apply (GzZrC6hU.munch_agree (p + 16) (p + 120) m2 m3 a MU3); lia. }
        assert (INV3 : INVX m3 st1 d1 LBL2 fc' g3)
          by exact (HX_store m2 m3 st1 d1 LBL2 fc' g2 g3 INV2 WM3 MI3 (munch_blk m2 m3 _ _ MU3 ltac:(lia) ltac:(lia))
                      eq_refl eq_refl).
        exact (KEXIT 0 _ m3 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) u0 u1 u2 (Z_to_bv 64 r) a1' a2' a3'
                 a4' ua5 ua6 ua7 s2' (Z_to_bv 64 (-1)) u3 u4 u5 u6 F' INV3 HW3 (or_introl eq_refl)).
      +  
        intros Hrne Hsk0 m3 a1' a2' a3' a4' MU3 WM3 MI3 Hc3.
        assert (Er0 : r = 0) by (destruct RES as [[E _]|[E _]]; [exact E| exact (False_ind _ (Hrne E))]).
        pose proof (DRN Er0) as Hav2.
        set (g3 := GzZrW4U.zupd n g2) in *.
        unfold GzZrC5U.zcont. cbv zeta. rewrite (proj2 (Z.eqb_neq r (-1)) Hrne).
        lazymatch goal with |- context [if (?c =? 0) then _ else _] =>
          replace (c =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsk0) end.
        cbv beta iota.
        assert (HW3 : GzZrC0U.ZWH m3 d1 LBL2 p g3).
        { apply (GzZrC2hU.zwh_zupd2 m2 m3 d1 LBL2 p g2 n pa2 ma2 ia2 oa2 nx2 st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 q1 q2 q3 q4
                   Hmd2 Hhv2 Hwh2 HIH2 Hrep2 Hrest2 Hr2 Hb2);
            [| exact L1' | exact L2' | exact L3' | exact L4' | exact WM3 | | | exact Hc3].
          - rewrite Ek2, Ekc. rewrite Eac in Ea2. lia.
          - apply (fp_agree st1 LBL2 m2 m2 m3 (Lof d1 LBL2) g2 (p + 16) (p + 120) RH2 HIH2 MU3).
            intros a Ha. unfold gz_state_w. lia.
          - intros a Ha. apply (GzZrC6hU.munch_agree (p + 16) (p + 120) m2 m3 a MU3); lia. }
        assert (INV3 : INVX m3 st1 d1 LBL2 fc' g3)
          by exact (HX_store m2 m3 st1 d1 LBL2 fc' g2 g3 INV2 WM3 MI3 (munch_blk m2 m3 _ _ MU3 ltac:(lia) ltac:(lia))
                      eq_refl eq_refl).
        assert (Ek3 : gz_skip g3 = gz_skip g - n)
          by (unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_skip]; rewrite Hav2, Ek2, Ekc; lia).
        assert (Es3 : gz_size g3 = gz_size g)
          by (unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2, Esc; reflexivity).
         
        assert (Hk0 : 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
        { destruct HIH as (_ & HIN0 & _).
          assert (Ib : In b (gz_blks g))
            by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_in g b s Ein)).
          destruct (HIN0 b Ib) as (k0 & Ek0 & Ik0). rewrite Ek in Ek0. injection Ek0 as <-.
          destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik0))
            as (H0 & _ & H2). lia. }
        pose proof (@ATOP_hi rc) as AH.
        pose proof (Hap b k (in_owned_in g b s Ein) Ek) as Hapk.
        assert (HZ3 : bytes_at PS m3 (blk_addr k) (zbytes (firstn (Z.to_nat (gz_size g3)) s))).
        { rewrite Es3.
          assert (LZ : Z.of_nat (length (zbytes (firstn (Z.to_nat (gz_size g)) s))) <= blk_size k).
          { unfold zbytes. rewrite map_length, firstn_length. lia. }
          apply (GzZrC2U.bytes_at_agree m2 m3 _ _); [apply (GzZrC2U.bytes_at_agree m1 m2 _ _);
                                                    [apply (GzZrC2U.bytes_at_agree m m1 _ _ HZ)|]|].
          - intros a Ha. apply (GzZrC6hU.munch_agree (p + 136) (p + 148) m m1 a MU1); lia.
          - intros a Ha. apply (IBK b s k a ltac:(rewrite Eic; exact Ein) Ek). lia.
          - intros a Ha. apply (GzZrC6hU.munch_agree (p + 16) (p + 120) m2 m3 a MU3); lia. }
        assert (Ek1 : Lof d1 LBL2 b = Some k).
        { destruct (proj1 BUFK b s ltac:(rewrite Eic; exact Ein)) as (s1' & _ & EL). rewrite EL. exact Ek. }
        assert (Ent0 : GzRunS.gz_ntick es = 0%nat).
        { unfold GzZrC0U.ntz in Ent. rewrite Er0 in Ent. cbn [fst Z.eqb] in Ent. lia. }
        apply (IH g3 m3 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) u0 u1 u2 (Z_to_bv 64 r) a1' a2' a3'
                 a4' ua5 ua6 ua7 u3 u4 u5 u6 F').
        * rewrite Ek3. lia.
        * exact INV3.
        * exact HW3.
        * rewrite Es3. exact Hsz.
        * rewrite Ek3. split; [| lia]. rewrite <- Ek3. lia.
        * unfold g3, GzZrW4U.zupd. cbn [gz_set_skip gz_set_pos gz_avail_in]. exact Hav2.
        * exists b, s, k. split; [unfold g3, GzZrW4U.zupd; cbn [gz_set_skip gz_set_pos gz_in];
                                  rewrite Ein2, Eic; exact Ein|].
          split; [exact Ek1| exact HZ3].
        * rewrite Ean1, (tick_end0 _ _ Ent0). exact Ean.
        * exact SW1.
  Qed.
End ZeroLoop.
