(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzRepsC GzCallConcP GzZrC0 GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).



From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun
  GzWriteRunPf GzCompRunPf GzWokC LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC0b GzZrC1 GzZrC1b GzZrC3 GzZrC5 GzZrC5d GzZrC8m GzZrC9a GzZrC9h
  ZliftSeqDP ZliftSKitP GzKeepSeqP GzFpResultInstP GzRpresFreshP GzBmapLawsInstP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompGenP.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation blk := MallocBlocks.block.
Module CGP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompGenP.

#[local] Abbreviation WPOSTP := (GzWriteS.gz_w_post PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
                                  GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep
                                  GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok).

Local Ltac sb H := apply GzZrC3.sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

 
Lemma gz_error_m_availP : forall g err msg al, gz_avail_in (gz_error_m g err msg al) = gz_avail_in g.
Proof.
  intros g err msg al. unfold gz_error_m.
  destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [| destruct al]|]; reflexivity.
Qed.

Lemma gz_error_h_availP : forall {G} (hk : ZHooksS.gzhooks G) (g : gzst) (err : Z) (msg : option (list Z)) (gh : G)
    (x : gzst) (gh' : G),
  GzErrorS.gz_error_h hk g err msg gh = Prog.MRet (x, gh') -> gz_avail_in x = gz_avail_in g.
Proof.
  intros G hk g err msg gh x gh' H. unfold GzErrorS.gz_error_h in H.
  apply GzZrC3.sbind_mret in H. destruct H as (u & gh1 & _ & H).
  destruct msg as [s|].
  - revert H. destruct (err =? Z_MEM_ERROR); intro H.
    + apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_availP.
    + apply GzZrC3.sbind_mret in H. destruct H as (r & gh2 & _ & H).
      apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_availP.
  - apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_availP.
Qed.

Lemma gz_init_avail_allP : forall {G} (hk : ZHooksS.gzhooks G) (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk (GzErrorS.gz_error_h hk) g gh = Prog.MRet (a, gh') -> gz_avail_in (snd a) = gz_avail_in g.
Proof.
  intros G hk g gh a gh' H. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply GzZrC3.sret_mret in H. destruct H as [-> _]. reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply GzZrC3.sret_mret in H. destruct H as [-> _]. reflexivity.
           ++ sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
              eapply gz_error_h_availP; eassumption.
        -- sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
           eapply gz_error_h_availP; eassumption.
      * sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
        eapply gz_error_h_availP; eassumption.
  - sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
    eapply gz_error_h_availP; eassumption.
Qed.

 
Lemma comp_init_seq_c : forall g flush d st (Q : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> 0 <= flush <= 5 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (GzWriteS.gz_init_z g d) st Q1 ms ->
  (forall r g1 es d1 st1 ms1,
     GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) -> (r = 0 \/ r = -1) ->
     (r = 0 -> gz_size g1 = gz_want g /\ gz_skip g1 = gz_skip g) ->
     gz_avail_in g1 = gz_avail_in g ->
     GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g1), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => CGP.ck flush (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_comp_z g [] flush d) st Q ms.
Proof.
  intros g flush d st Q ms Q1 WW Hs0 FL SW Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
    as ([r g1] & gh1 & es & Erun & _ & Esch & Ecfg & Hev & Etk & Ent & _ & _ & SW1 & Hw).
  pose proof (GzZrC3.gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
  pose proof (GzZrC8m.gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
  pose proof (gz_init_avail_allP _ g _ _ _ Erun) as RAV. cbn [snd] in RAV.
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Hev.
  pose proof (GzZrC8m.wok_want g (proj1 WW)) as HWt.
  unfold GzWriteS.gz_comp_z.
  refine (GzZrC5.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => CGP.ck flush rg hk)) d st Q ms _ _).
  { cbv beta. unfold gz_comp_x at 1. rewrite (proj2 (Z.eqb_eq _ _) Hs0). cbv iota.
    rewrite !(CGP.sbind_run _ _ _ _ _ Erun). unfold CGP.ck. cbv beta iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb]. unfold gz_comp_x.
      rewrite (proj2 (Z.eqb_neq (gz_size g1) 0) ltac:(rewrite (proj1 (R0 eq_refl)); lia)). reflexivity.
    - reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, CGP.ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1. unfold CGP.ck. cbv iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb].
      destruct (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 FL
                  ltac:(rewrite (proj1 (R0 eq_refl)); lia) (Permutation_refl _)
                  (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1)
        as (a' & gh' & es' & E' & _ & S' & C' & _).
      exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto.
    - eexists; eexists; split; [reflexivity| cbn; auto]. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, CGP.ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (CGP.ck_lfr ZHooksD.G0 flush (r, g1) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
           (fun rg hk => CGP.ck flush rg hk)
           d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Erun E2l Hi).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g1 es d1 st1 ms1 Hw R01 R0 RAV Hev Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

#[local] Abbreviation ZWHCP := (GzWriteS.gz_whandle_c PS GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC).
#[local] Abbreviation ZCPOSTCP := (GzWriteS.gz_c_post_c PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                     GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap
                                     GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
                                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC).

 
Lemma whc_size0P : forall m d (LBL : list blk) p g, ZWHCP m d LBL p g -> gz_size g = 0 -> GzZrC0.ZWH m d LBL p g.
Proof.
  intros m d LBL p g (HM & HR & HH & (W & C) & HI) Hs0.
  refine (conj HM (conj HR (conj HH (conj (conj _ C) HI)))).
  split; [| exact (proj2 W)].
  apply (GzWokC.gz_wokc_wok g (proj1 W)). intros Hn. exfalso. exact (Hn Hs0).
Qed.

Section CompGenCP.
  Context {rc : runConstT}.

   
  Lemma comp_exit_c : forall (HP : mem -> DS -> list blk -> Z -> gzst -> Prop) (D T : Z) (m0 : mem) (st0 : PState)
      (d0 : DS) (LB LBL0 : list blk) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z) (g0 : gzst)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem) (Xk : Z -> Prop) (r : Z) (gF : gzst)
      (mF : mem) (stF : PState) (dF : DS) (LBLF : list blk) (fcF : bv 32)
      (ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s3' s4' s5' s6' s7' s8' s9' t3 t4 t5 t6 : word)
      (F' : bvmap 5 word),
    GzZrC0.ZCPRE D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 96 <= D ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    GzZrC1.ZCPOSTC (Z_to_bv 64 (bv_unsigned sp + -96)) tp LB LBL0 Xk lo m1 stF dF mF LBLF fcF B ->
    rw_cells PS mF (bv_unsigned sp + -96) (CGP.cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    (forall a, Xk a -> gzfp (Lof d0 LBL0) p g0 a \/ bv_unsigned sp + -96 <= a < bv_unsigned sp) ->
    GzCallP.gz_bkeep d0 dF LBL0 (gzfp (Lof d0 LBL0) p g0) -> GzCallP.gz_lkeep GzCallConcP.gzc_bmap d0 dF LBL0 LBLF ->
    HP mF dF LBLF p gF ->
    evt PS (WPOSTP HP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0 ((r, gF), dF) stF)
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 r)
               s3' s4' s5' s6' s7' s8' s9' s10 s11 t3 t4 t5 t6)
          F' (Z_to_bv 64 (AddrPS.f_gz_comp + 652)) fcF None mF (seg_rom PS)).
  Proof.
    intros HP D T m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xk r gF mF stF
      dF LBLF fcF ra' t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s3' s4' s5' s6' s7' s8' s9' t3 t4 t5 t6 F'
      PRE HD MU1 WM1 CP FR HX BK LK HPF.
    destruct (GzZrC1b.zcpre_mem D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
      by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    rewrite Espk in STF.
    eapply (CGP.comp_epi ra' gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 r) s3' s4' s5' s6' s7' s8' s9'
              s10 s11 t3 t4 t5 t6 F' fcF mF lo sp j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra _ FR STF LO0 ltac:(lia) SPR).
    intros STE.
    unfold GzWriteS.gz_w_post. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fcF, mF, LBLF.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact HPF]]].
    apply (GzZrC9a.zpost_wf D T m0 st0 d0 LB LBL0 ra sp (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc0 fcF lo B m1 mF mF Xk
             (gzfp (Lof d0 LBL0) p g0) stF dF LBLF PRE).
    - rewrite Espk. lia.
    - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
    - exact WM1.
    - exact CP.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
      cbn [CGP.cfr cells_size csize] in STK.
      replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
        with (bv_unsigned sp) in STK by lia.
      exact STK.
    - intros a Ha. rewrite Espk. exact (HX a Ha).
  Qed.
End CompGenCP.

Local Ltac hp_leaf WH STR AV Ein Eout Hs0 :=
  first [ exact WH
        | (intros _; exact STR)
        | exact AV
        | (intros ? ? Hx; rewrite Ein in Hx; discriminate)
        | (intros ? ? Hx; rewrite Eout in Hx; discriminate)
        | (intros ? _ Hx; exfalso; exact (Hx Hs0))
        | (intros ? ? ? ? Hx; rewrite Ein in Hx; discriminate) ].
Local Ltac hp_tree WH STR AV Ein Eout Hs0 :=
  first [ hp_leaf WH STR AV Ein Eout Hs0
        | (split; [hp_tree WH STR AV Ein Eout Hs0 | hp_tree WH STR AV Ein Eout Hs0]) ].

 
Lemma wok_gpat_sized : forall g a, gz_wok g -> gz_size g <> 0 -> gz_next_in g = GpAt a -> a = 0.
Proof.
  intros g a W S E. unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HN).
  destruct (HN S) as (_ & _ & HP & _).
  destruct HP as [(_ & [HAt|(q & Hq & _)])|(q & Hq & _)]; congruence.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipCompress Require Spec Plain.

Section GzCompAtCPglue.
  Context {rc : runConstT}.
  Variables (D T Di Ti Db Tb : Z).
  Hypothesis HINIT : GzZrC0b.zinit_at5 Di Ti.
  Hypothesis HBODYC : GzCompAtCP.zcomp_body_at5_c Db Tb.
  Hypothesis HB : 0 <= Di /\ Di + 96 <= D /\ 0 <= Db /\ Db <= D /\ 0 <= Ti /\ Ti <= T /\ 0 <= Tb /\ 7 + Tb <= T.

   
  Theorem compress_link : GzipCompress.Spec.contract (GzipCompress.Plain.image D T).
  Proof using HB HBODYC HINIT.
    apply (GzipCompress.Plain.lift D T). change (GzCompAtCP.zcomp_at5_c D T).
    destruct HB as (HDi0 & HDi & HDb0 & HDb & HTi0 & HTi & HTb0 & HTb).
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush ext lo B Ha0 Ha1 HFL HW HE1 HAt0 HE2 PRE.
    assert (Ea0 : a0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (GzZrC1b.zcpre_mem D T m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH & LR0 & ND0 & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (Etp & HSP16 & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _ & IDS0).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof HS as (k & Ek & Eka & Hks).
    pose proof HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (_ & _ & Hbel).
    assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
    assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
    assert (HLS : lo + 96 <= bv_unsigned sp) by (clear - Hlo HDi HDi0; lia).
    assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (PSP : p + 248 <= bv_unsigned sp - 96) by (clear - Eka Hks Hbel HAT Hlo HDi HDi0; lia).
    pose proof (proj1 (proj1 Hwh)) as WK.
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0 | Hsn].
    -  
      pose proof (whc_size0P m d LBL p g HW Hs0) as HWs.
      pose proof WK as WK'. unfold GzWokC.gz_wokc in WK'.
      destruct WK' as (_ & HW8 & HWw2 & _ & _ & _ & _ & _ & HSZ0 & _).
      destruct (HSZ0 Hs0) as (Ein & Eout & _ & Eav).
      assert (Eext : ext = []) by (apply HE2; right; exact Eav). subst ext.
      pose proof HWs as (_ & _ & _ & Hwhs & _).
      pose proof (proj1 Hwhs) as WW.
      pose proof (CGP.cg_sys_wf D T m st d LB LBL ra sp tp fc lo B PRE) as SW.
      pose proof (CGP.cg_state_listed m d LBL p g HWs) as HSL.
      assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a /\ a < ATOP).
      { intros a Ha. destruct (CGP.cg_fp_listed d LBL p g a HSL Ha) as (k0 & Hk0 & Hka).
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k0 RH ltac:(apply in_or_app; right; exact Hk0))
          as (H0 & _ & H2).
        clear - Hka H0 H2. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g [] flush d) st
                                         (ZCPOSTCP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (CGP.comp_to_init ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hs0 Hc L1 L2 L3 L4 ST HLO
               HLS HSH (or_introl PSP) MI).
      intros m1 j FR1 ST1 MU1 WM1 MI1 _.
      assert (HW1 : GzZrC0.ZWH m1 d LBL p g).
      { apply (CGP.cg_zwh_agree m m1 d LBL p g HWs WM1). intros a Ha.
        destruct (FPB a Ha) as (H0 & H2).
        apply MU1. rewrite (CGP.cg_wa_val a ltac:(clear - H0 H2 AH; lia)). cbn [outside].
        split; [clear - H2 HAT HLS; lia| exact I]. }
      assert (PREI : GzZrC0.ZCPRE Di Ti m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gz_comp + 72))
                       (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc lo B).
      { replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        apply (CGP.zpre_push96 D T Di Ti m m1 st d LB LBL ra _ sp tp fc lo B PRE HDi0 HDi ltac:(lia)
                 ltac:(clear - Hbud HTi; lia) CGP.cg_ra72_even MU1 WM1 MI1).
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST1. }
      apply (comp_init_seq_c g flush d st _ _
               (GzZrC0b.ZWPOST5 GzZrC0.ZWH (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp
                  (Z_to_bv 64 p) a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m1 g d) WW Hs0 HFL SW).
      { exact (HINIT (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2
                 (Z_to_bv 64 p) a1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
                 st d LB LBL p g lo B ltac:(apply unsigned_lit; lia) HW1 Hs0 PREI). }
      intros r g1 es d1 st1 ms1 WR R01 R0 RAV EV NT ALN ESC ECF SW1 Q1H.
      unfold GzZrC0b.ZWPOST5 in Q1H. cbv beta iota in Q1H.
      destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m2
                       & LBL2 & Ems & CPI & BKI & LKI & HW2).
      subst ms1. rewrite CGP.cg_ret72.
      pose proof WR as (WW1 & PW & ESELF & _). cbn [snd] in WW1, PW, ESELF.
      assert (Espk : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
        by (apply unsigned_lit; lia).
      pose proof CPI as CPI0. destruct CPI0 as [DPI [_ [NDI IDI]]].
      destruct DPI as (MI2 & ST2 & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
      rewrite Espk in ST2, RP2.
      assert (FR2 : rw_cells PS m2 (bv_unsigned sp + -96) (CGP.cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { apply (CGP.cg_frame_kept sp tp lo (LB ++ LBL) (gzfp (Lof d LBL) p g) m1 m2 j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                 HAT HLS HSH Etp RP2).
        - intros a Ha. destruct (FPB a Ha) as (_ & H2). clear - H2 HAT HLS. lia.
        - exact FR1. }
      assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7).
      { rewrite ALN. unfold GzRunFacts.gz_tick_end.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - Han Hbud NT HTb HTb0; lia).
        clear - NT. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                                        (fun hk => CGP.ck flush (r, g1) hk) d1) st1
                                         (ZCPOSTCP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (CGP.comp_after_init (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) gp tp t0' t1' t2' (Z_to_bv 64 p) a1 a1' a2' a3' a4'
               a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 r sp _
               ltac:(destruct R01 as [-> | ->]; lia)).
      +  
        intros Er. subst r.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g1, []) d1 st1 _ _)).
        unfold DslMonad.retD. apply implM_ret.
        unfold GzWriteS.gz_c_post_c. cbv beta iota.
        apply (comp_exit_c _ D T m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 (gzfp (Lof d LBL) p g) (-1) g1 m2 st1 d1 LBL2 fc' (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) t0' t1' t2'
                 (Z_to_bv 64 p) a1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s3 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6' F'
                 PRE ltac:(lia) MU1 WM1 CPI FR2 (fun a Ha => or_introl Ha) BKI LKI).
        assert (AVg : gz_avail_in g1 <= gz_avail_in g) by (clear - RAV; lia).
        pose proof (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW2) as HW2c.
        hp_tree HW2c HW2 AVg Ein Eout Hs0.
      +  
        intros Er.
        assert (Er0 : r = 0) by (destruct R01 as [E0|E0]; [exact E0| contradiction]). subst r.
        destruct (R0 eq_refl) as (Esz1 & _).
        assert (Hsn1 : gz_size g1 <> 0) by (rewrite Esz1; clear - HW8; lia).
        rewrite Eav in RAV.
        refine (GzZrC5.zliftS_run_eq _ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                  d1 st1 _ _ _ _); [reflexivity|].
        assert (CPsp : GzZrC1.ZCPOSTC sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m2 LBL2 fc' B).
        { apply (GzZrC9a.zpost_wf D T m st d LB LBL ra sp (Z_to_bv 64 (bv_unsigned sp + -96)) tp fc fc' lo B m1 m2 m2
                   (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g) st1 d1 LBL2 PRE).
          - rewrite Espk. lia.
          - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
          - exact WM1.
          - exact CPI.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI2.
          - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as STK.
            cbn [CGP.cfr cells_size csize] in STK.
            replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
              with (bv_unsigned sp) in STK by lia.
            exact STK.
          - intros a Ha. left. exact Ha. }
        assert (PREB : GzZrC0.ZCPRE Db Tb m2 st1 d1 LB LBL2 ra sp tp fc' lo B).
        { apply (GzZrC9a.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (gzfp (Lof d LBL) p g) st1 d1 m2 LBL2 fc'
                   PRE CPsp).
          - intros a Ha. exact (CGP.cg_in_blks_app_l LB LBL a (CGP.cg_fp_listed d LBL p g a HSL Ha)).
          - exact HDb.
          - exact Hra.
          - exact ESC.
          - exact ECF.
          - exact (proj1 TK).
          - clear - TK Hbud HTb. lia. }
        pose proof (GzZrC9h.zwh_blks m2 d1 LBL2 p g1 HW2) as (NDO & INC).
        assert (HB1 : implM PS (GzWriteS.gz_comp_z g1 [] flush d1) st1
                        (ZCPOSTCP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL2 lo B p m2 g1 d1)
                        (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) (Z_to_bv 64 (bv_unsigned sp - 96)) gp tp t0' t1' t2'
                                 (Z_to_bv 64 p) a1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
                                 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                            F' (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) fc' None m2 (seg_rom PS))).
        { apply (HBODYC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (AddrPS.f_gz_comp + 72)) t0' t1' t2'
                   a1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6'
                   F' fc' m2 m2 j st1 d1 LB LBL2 p g1 flush [] lo B Ha1 HFL
                   (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW2) Hsn1).
          - intros a _ Hav. rewrite RAV in Hav. lia.
          - intros a Ea _. exact (wok_gpat_sized g1 a (proj1 WW1) Hsn1 Ea).
          - intros _. reflexivity.
          - exact PREB.
          - apply Frame.munch_refl.
          - apply wmono_refl.
          - exact MI2.
          - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST2.
          - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact FR2. }
        replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        unfold GzWriteS.gz_comp_z in HB1.
        pose proof (GzKeepSeqP.zliftS_oldkeep_runLd raw_malloc raw_free PS _ ZHooksD.G0
                      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                      GzCompRunPf.ntk 1 d1 (gz_blks g1) (GzCompRunPf.rc_rel g1 (gz_blks g1)) 1 st1 _ _
                      (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 HFL Hsn1 (Permutation_refl _))
                      SW1 GzCompRunPf.ntk_le1 NDO INC NDI (proj1 IDI) ltac:(clear - TK Han; lia)
                      ltac:(clear - TK Hbud HTb HTb0; lia) HB1) as HB2.
        apply (implM_mono PS _ _ _ _ _ HB2).
        intros [[[r' g'] ext'] d'] st' ms' [HP OK]. cbn [snd] in OK.
        unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HP |- *. cbv beta iota in HP |- *.
        destruct HP as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F'' & fc'' & m' & LBL'
                        & Ems' & CPB & BKB & LKB & HPB).
        destruct HPB as (WHc' & _ & STR' & AV' & _).
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F'', fc'', m', LBL'.
        split; [exact Ems'|].
        assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
        { intros b Hb. apply (Permutation_in _ PW) in Hb.
          exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b Han ltac:(clear - NT Hbud HTb HTb0; lia) EV Hb). }
        assert (FPY : forall a, gzfp (Lof d1 LBL2) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha.
          destruct (GzFpResultInstP.gz_fp_keepP st1 d d1 LB LBL LBL2 m2 p g g1 (gzfp (Lof d LBL) p g) RH2 LR0 ND0 LR2 NDI
                      LV2 BKI IDS0 ESELF BREL a Ha) as [H1|[H1|H1]];
            [left; exact H1| left; exact H1| right; exact H1]. }
        split; [| split; [| split]].
        * apply (GzZrC1.cpost_shrink sp tp LB LBL LBL' (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) lo B m m' st' d'
                   fc'' (GzZrC1.cpost_trans sp tp LB LBL LBL2 LBL' _ _ lo B m m2 m' st1 st' d1 d' fc' fc'' CPsp CPB)).
          intros a Ha. destruct (FPY a Ha) as [He|Hn]; [left; exact He| right]. split.
          -- apply (GzRpresFreshP.gz_rclient_freshP st1 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a RH2).
             ++ exact (CGP.cg_in_blks_app_l LB LBL2 a
                         (CGP.cg_fp_listed d1 LBL2 p g1 a (CGP.cg_state_listed m2 d1 LBL2 p g1 HW2) Ha)).
             ++ exact Hn.
             ++ destruct (CGP.cg_fp_listed d1 LBL2 p g1 a (CGP.cg_state_listed m2 d1 LBL2 p g1 HW2) Ha) as (k0 & Hk0 & Hka).
                destruct (GzCallConcP.gzc_rheap_below st1 (LB ++ LBL2) m2 k0 RH2
                            ltac:(apply in_or_app; right; exact Hk0)) as (_ & _ & H2).
                clear - Hka H2 HAT HLS. lia.
          -- intros HL. apply Hn. exact (CGP.cg_in_blks_app_l LB LBL a HL).
        * exact (CGP.cg_bkeep_comp d d1 d' LB LBL LBL2 (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) BKI LV2 BKB FPY).
        * assert (NDL2 : List.NoDup (map blk_id LBL2)).
          { pose proof (GzBmapLawsInstP.rheap_nodup_P st1 (LB ++ LBL2) m2 RH2) as NDA.
            rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
          exact (GzKeepSeqP.gz_lkeep_trans d d1 d' LBL LBL2 LBL' LKI LKB OK (proj1 IDS0) (proj1 TK) LR0 LR2 NDL2).
        * assert (AVg : gz_avail_in g' <= gz_avail_in g) by (clear - AV' RAV Eav; lia).
          hp_tree WHc' (STR' HW2) AVg Ein Eout Hs0.
    -  
      assert (Hsz : 0 < gz_size g < 2^31).
      { unfold GzWokC.gz_wokc in WK. destruct WK as (_ & HW8 & HW2 & _ & _ & _ & _ & _ & _ & HNZ).
        destruct (HNZ Hsn) as (Eszw & _). clear - Eszw HW8 HW2. lia. }
      assert (PREb : GzZrC0.ZCPRE Db Tb m st d LB LBL ra sp tp fc lo B).
      { exact (GzZrC9a.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m LBL fc PRE
                 (GzZrC1b.cpost_refl D T m st d LB LBL ra sp tp fc lo B (fun _ => False) PRE ltac:(lia))
                 (fun a H => False_ind _ H) HDb Hra eq_refl eq_refl (Z.le_refl _) ltac:(clear - Hbud HTb HTb0; lia)). }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g ext flush d) st
                                         (ZCPOSTCP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (CGP.comp_entry_sized ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
               t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _ Hp HPH Hsz Hc L1 L2 L3 L4 ST
               HLO HLS HSH (or_introl PSP) MI).
      intros m' j a0' FR ST' MU WM MI' _.
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in FR, ST' |- * by lia.
      exact (HBODYC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a1 a0' a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 F fc m m' j st d LB LBL p g flush ext lo B
               Ha1 HFL HW Hsn HE1 (HAt0 Hsn) HE2 PREb MU WM MI' ST' FR).
  Qed.

  Theorem zcomp_at5_c_general : GzCompAtCP.zcomp_at5_c D T.
  Proof using HB HBODYC HINIT.
    exact (GzipCompress.Plain.lower D T compress_link).
  Qed.
End GzCompAtCPglue.

 
Lemma wok_gpat0P : forall g a, gz_wok g -> gz_next_in g = GpAt a -> 0 < gz_avail_in g -> False.
Proof.
  intros g a W E H.
  destruct (Z.eq_dec (gz_size g) 0) as [S0|S0].
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & W9 & _).
    destruct (W9 S0) as (_ & _ & _ & A0). lia.
  - unfold gz_wok in W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10).
    specialize (W10 S0). decompose [and or ex] W10; try lia; congruence.
Qed.

Section GzCompAtCPbridge.
  Context {rc : runConstT}.

  

  Lemma zcomp_at5_of_c : forall D T, GzCompAtCP.zcomp_at5_c D T -> GzZrC0b.zcomp_at5 D T.
  Proof.
    intros D T H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 HFL HW HE1 HE2 PRE.
    pose proof HW as (_ & _ & _ & (WW & _) & _).
    eapply implM_mono.
    - apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g flush ext lo B Ha0 Ha1 HFL (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW)).
      + intros a Ea Pa. exfalso. exact (wok_gpat0P g a (proj1 WW) Ea Pa).
      + intros S a Ea _. exact (wok_gpat_sized g a (proj1 WW) S Ea).
      + exact HE2.
      + exact PRE.
    - intros [[[r g'] x] d'] st' ms' HQ.
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HQ.
      unfold GzZrC0b.ZCPOST5, GzZrC0b.ZWPOST5.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & LBL'
                      & E & CP & BK & LK & (_ & BF & STR & _ & _ & IBK)).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m', LBL'.
      exact (conj E (conj CP (conj BK (conj LK (conj (STR HW) (conj BF IBK)))))).
  Qed.
End GzCompAtCPbridge.
