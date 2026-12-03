(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS ZliftSKitP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC AddrUS RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrW2U GzZrC0U GzZrC0bU GzZrC5U GzZrC5dU GzZrC7U GzZrC8mU GzZrC8pU GzZrC9hU GzZrC0dU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Lemma wok_avail : forall g, gz_wok g -> gz_size g <> 0 -> 0 <= gz_avail_in g <= 2 * gz_want g.
Proof.
  intros g W Hs. pose proof (GzZrC8mU.wok_want g W) as HWt.
  unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
  specialize (W10 Hs). decompose [and or ex] W10; lia.
Qed.

Lemma wok_gpat : forall g a, gz_wok g -> gz_size g <> 0 -> gz_next_in g = GpAt a -> gz_avail_in g = 0.
Proof.
  intros g a W Hs E. unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
  specialize (W10 Hs). decompose [and or ex] W10; try lia; congruence.
Qed.

Lemma ra44_even : bv_unsigned (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma ra72_even : bv_unsigned (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.

Section ZeroEntry.
  Context {rc : runConstT}.
  Variables (Dc Tc Di Ti : Z).
  Hypothesis HCOMP : GzZrC0bU.zcomp_at5 Dc Tc.
  Hypothesis HINIT : GzZrC0bU.zinit_at5 Di Ti.
  Hypothesis CNZ : GzZrC0U.CNZ_stmt.
  Hypothesis F2G8 : GzZrC0dU.F2G8_stmt.
  Hypothesis WANT8 : forall g, gz_wok g -> 8 <= gz_want g.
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
  Hypothesis HX_store_in : forall m m' st d LBL fc g b s s' k, INVX m st d LBL fc g -> GzZrC0U.ZWH m d LBL p g ->
    gz_in g = Some (b, s) -> Lof d LBL b = Some k -> Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ (blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) -> m' x = m x) ->
    INVX m' st d LBL fc (gz_set_in (Some (b, s')) g).
   
  Hypothesis HX_preI : forall m st d LBL fc g ra', INVX m st d LBL fc g -> DState.d_alloc_n d + Ti < 2^31 ->
    bv_unsigned ra' mod 2 = 0 -> GzZrC0U.ZCPRE Di Ti m st d LB LBL ra' (Z_to_bv 64 (bv_unsigned spe + -48)) tp fc lo B.

  Lemma zfrom52 : forall (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (ra' t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g -> GzZrC0U.ZWH m d LBL p g ->
    8 <= gz_size g < 2^31 -> 0 < gz_skip g < 2^63 ->
    DState.d_alloc_n d + Tc < 2^31 -> 0 <= DState.d_alloc_n d -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzZrC8mU.zk2 g hk) d) st Q
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gz_zero + 60)) fc None m (seg_rom PS)).
  Proof.
    intros g m st d LBL fc ra' t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 F INV HW Hsz Hsk Hbud Han SW.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (wok_avail g (proj1 (proj1 Hwh)) ltac:(lia)) as Hav.
    pose proof (GzZrC8mU.wok_want g (proj1 (proj1 Hwh))) as HWt.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (GzZrW2U.zero_avail ra' gp tp t0 t1 t2 s1 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 spe _
              Hp HPH ltac:(lia) Hc L1 L2 L3 L4).
    -  
      intros Hav0 a0'.
      apply (GzZrC8mU.zk2_avail0 g d st Q _ Hav0).
      exact (GzZrC7U.zfirst Dc Tc (DState.d_alloc_n d) HCOMP CNZ F2G8 Hbud Han HTc gp tp s4 s5 s6 s7 s8 s9 s10 s11
               spe p LB lo B Hp HPH Q INVX HX_mi HX_heap HX_ids HX_store HX_pre HX_post KEXIT HX_store_in
               g m st d LBL fc ra' t0 t1 t2 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 F INV HW Hsz Hsk Hav0 eq_refl SW).
    -  
      intros Hav0.
      pose proof (HX_pre m st d LBL fc g (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) INV Hbud ra72_even) as PRE0.
      apply (GzZrC8pU.zero_comp0_seq4 CNZ F2G8 g d st Q _
               (GzZrC0bU.ZCPOST5 (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp
                  (Z_to_bv 64 p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
               (proj1 Hwh) ltac:(lia) Hav0 SW
               (proj1 (GzZrC9hU.zwh_blks _ _ _ _ _ HW)) (proj2 (GzZrC9hU.zwh_blks _ _ _ _ _ HW))
               (proj1 (HX_ids _ _ _ _ _ _ INV)) (proj2 (HX_ids _ _ _ _ _ _ INV)) Han ltac:(lia)).
      + exact (HCOMP (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2
                 (Z_to_bv 64 p) s1 (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g
                 ZW_NO_FLUSH [] lo B ltac:(apply unsigned_lit; lia) eq_refl ltac:(cbv; split; discriminate) HW
                 ltac:(intros a E Hlt; exfalso; pose proof (wok_gpat g a (proj1 (proj1 Hwh)) ltac:(lia) E); lia)
                 (fun _ => eq_refl) PRE0).
      + intros r g2 ext' es d1 st1 ms1 Hcm EVO OKP Ent DRN Ean1 Esc1 Ecf1 SW1 HQ1.
        unfold GzZrC0bU.ZCPOST5, GzZrC0bU.ZWPOST5 in HQ1. cbv beta iota in HQ1.
        destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                         & Ems & CP & BK & LK & HW2 & BUFK & IBK).
        subst ms1.
        destruct Hcm as (WW2 & PERM & (Eself & Es2 & _ & _ & Ek2 & _) & RES). cbn [snd fst] in *.
        assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1)
          by (pose proof Ent as E'; unfold GzZrC0U.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
        assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0).
        { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
          exact (GzZrC5dU.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b0 Han ltac:(lia) EVO Hb0). }
        assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
        { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq (GzRunS.gz_ntick es) (DState.d_alloc_n d)
                     Han ltac:(lia)). lia. }
        pose proof (HX_post m st d LBL fc m2 st1 d1 LBL2 fc' g g2 INV HW CP BK LK OKP HW2 Eself BREL Esc1 Ecf1 AM) as INV2.
        assert (Hr' : -2^63 <= r < 2^63) by (destruct RES as [[-> _]|[-> _]]; lia).
        replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_zero + 80))) with (Z_to_bv 64 (AddrUS.f_gz_zero + 80))
          by (symmetry; apply ret_pc_even; [lia| reflexivity]).
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        eapply (GzZrW2U.zero_after_comp0 (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) gp tp u0 u1 u2 (Z_to_bv 64 p) s1 s2 s3
                  ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m2 r spe _ Hr').
        * intros Hrm. subst r.
          unfold GzZrC8mU.zk3. cbv beta iota zeta. rewrite (Z.eqb_refl (-1)). cbv beta iota.
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 Q _)).
          apply implM_ret.
          exact (KEXIT (-1) g2 m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) u0 u1 u2 (Z_to_bv 64 (-1))
                   ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 u3 u4 u5 u6 F' INV2 HW2 (or_intror eq_refl)).
        * intros Hrne.
          assert (Er0 : r = 0) by (destruct RES as [[E _]|[E _]]; [exact E| exact (False_ind _ (Hrne E))]).
          apply (GzZrC8mU.zk3_ok r g2 d1 st1 Q _ Hrne).
          assert (Ent0 : GzRunS.gz_ntick es = 0%nat).
          { unfold GzZrC0U.ntz in Ent. rewrite Er0 in Ent. cbn [fst Z.eqb] in Ent. lia. }
          assert (Ean2 : DState.d_alloc_n d1 = DState.d_alloc_n d)
            by (rewrite Ean1; unfold GzRunFacts.gz_tick_end; rewrite Ent0; reflexivity).
          exact (GzZrC7U.zfirst Dc Tc (DState.d_alloc_n d1) HCOMP CNZ F2G8 ltac:(rewrite Ean2; exact Hbud)
                   ltac:(rewrite Ean2; exact Han) HTc
                   gp tp s4 s5 s6 s7 s8 s9 s10 s11 spe p LB lo B Hp HPH Q INVX HX_mi HX_heap HX_ids HX_store HX_pre HX_post KEXIT
                   HX_store_in g2 m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 80)) u0 u1 u2 (Z_to_bv 64 (-1))
                   (Z_to_bv 64 r) ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 u3 u4 u5 u6 F' INV2 HW2
                   ltac:(rewrite Es2; exact Hsz) ltac:(rewrite Ek2; exact Hsk) (DRN Er0) eq_refl SW1).
  Qed.

  Lemma zfrom_init : forall (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
      (t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g -> GzZrC0U.ZWH m d LBL p g -> gz_size g = 0 -> 0 < gz_skip g < 2^63 ->
    DState.d_alloc_n d + Ti < 2^31 -> 0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 7 + Tc < 2^31 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    implM PS (GzWriteS.gz_zero_z g d) st Q
      (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
               (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gz_init) fc None m (seg_rom PS)).
  Proof.
    intros g m st d LBL fc t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 F INV HW Hsz0 Hsk HbI Han0 Hbud SW.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof (GzZrC8mU.wok_want g (proj1 (proj1 Hwh))) as HWt.
    pose proof (WANT8 g (proj1 (proj1 Hwh))) as HW8.
    pose proof (HX_preI m st d LBL fc g (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) INV HbI ra44_even) as PREI.
    apply (GzZrC8pU.zero_init_seq4 CNZ g d st Q _
             (GzZrC0bU.ZWPOST5 GzZrC0U.ZWH (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp
                (Z_to_bv 64 p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
             (proj1 Hwh) Hsz0 SW
             (proj1 (GzZrC9hU.zwh_blks _ _ _ _ _ HW)) (proj2 (GzZrC9hU.zwh_blks _ _ _ _ _ HW))
             (proj1 (HX_ids _ _ _ _ _ _ INV)) (proj2 (HX_ids _ _ _ _ _ _ INV)) Han0 ltac:(lia)).
    - exact (HINIT (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2
               (Z_to_bv 64 p) s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g lo B ltac:(apply unsigned_lit; lia) HW Hsz0 PREI).
    - intros r g1 es d1 st1 ms1 Hwr EVO OKP R01 R0 Ent Ean1 Esc1 Ecf1 SW1 HQ1.
      unfold GzZrC0bU.ZWPOST5 in HQ1. cbv beta iota in HQ1.
      destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & fc' & m2 & LBL2
                       & Ems & CP & BK & LK & HW2).
      subst ms1.
      pose proof Hwr as (_ & PERM & Eself & _).    cbn [snd] in PERM, Eself.
      assert (BREL : forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
        exact (GzZrC5dU.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b0 Han0 ltac:(lia) EVO Hb0). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1).
      { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq _ _ Han0) by lia. lia. }
      pose proof (HX_post m st d LBL fc m2 st1 d1 LBL2 fc' g g1 INV HW CP BK LK OKP HW2 Eself BREL Esc1 Ecf1 AM) as INV2.
      assert (Hr' : -2^63 <= r < 2^63) by (destruct R01 as [-> | ->]; lia).
      replace (ret_pc (Z_to_bv 64 (AddrUS.f_gz_zero + 52))) with (Z_to_bv 64 (AddrUS.f_gz_zero + 52))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (GzZrW2U.zero_after_init (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) gp tp u0 u1 u2 (Z_to_bv 64 p) s1 s2 s3
                ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F' fc' m2 r spe _ Hr').
      + intros Hrm. subst r.
        unfold GzZrC8mU.zk1. cbv beta iota zeta. rewrite (Z.eqb_refl (-1)). cbv beta iota.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 _ d1 st1 Q _)).
        apply implM_ret.
        exact (KEXIT (-1) g1 m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) u0 u1 u2 (Z_to_bv 64 (-1))
                 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 u3 u4 u5 u6 F' INV2 HW2 (or_intror eq_refl)).
      + intros Hrne.
        assert (Er0 : r = 0) by (destruct R01 as [E|E]; [exact E| exact (False_ind _ (Hrne E))]).
        destruct (R0 Er0) as (Es1 & Ek1).
        assert (Ean2 : DState.d_alloc_n d1 <= DState.d_alloc_n d + 7 /\ 0 <= DState.d_alloc_n d1).
        { rewrite Ean1. unfold GzRunFacts.gz_tick_end.
          rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq _ _ Han0) by lia. lia. }
        refine (GzZrC5U.zliftS_run_eq _ (fun hk => GzZrC8mU.zk2 g1 hk) d1 st1 Q _ _ _).
        { cbv beta. unfold GzZrC8mU.zk1. cbv iota zeta. rewrite (proj2 (Z.eqb_neq _ _) Hrne). reflexivity. }
        exact (zfrom52 g1 m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrUS.f_gz_zero + 52)) u0 u1 u2 (Z_to_bv 64 (-1))
                 (Z_to_bv 64 r) ua1 ua2 ua3 ua4 ua5 ua6 ua7 s2 s3 u3 u4 u5 u6 F' INV2 HW2
                 ltac:(rewrite Es1; lia) ltac:(rewrite Ek1; exact Hsk) ltac:(lia) ltac:(lia) SW1).
  Qed.
End ZeroEntry.
