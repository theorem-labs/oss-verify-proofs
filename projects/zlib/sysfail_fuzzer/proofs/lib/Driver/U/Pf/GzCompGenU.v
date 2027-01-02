(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzCallP GzDpostSeqP ZliftSeqDP ZliftSKitP GzKeepSeqP
  GzFpResultP GzRpresFreshP GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRepsC GzWriteAtSU GzHandleSU RMalloc_iface
  RMalloc_ifaceP RMallocTree GzReadFrameHU GzRpresFreshU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC1U GzZrC1bU GzZrC5U GzZrC5dU GzZrC8mU GzZrC9aU GzZrC9hU GzZrC0fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation blk := MallocBlocks.block.
#[local] Abbreviation DEFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation Lof d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.

 
Section GzCompBodyU.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list blk -> mem -> Prop.
  Variable rpresS : list blk -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list blk -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list blk -> N -> option blk.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list blk -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option blk) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation whandle := (GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

  

  Definition zcomp_body_at5U (D T : Z) : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list blk)
           (p : Z) (g : gzst) (flush : Z) (ext : list Z) (lo B : Z),
      bv_signed y18 = flush -> 0 <= flush <= 5 -> whandle m d LBL p g -> gz_size g <> 0 -> ext = [] ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM psegsUS (GzWriteS.gz_comp_z g ext flush d) st
        (GzWriteS.gz_c_post_c psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
           gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp y5 y6 y7 (Z_to_bv 64 p) y9 y10 y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (Z_to_bv 64 Gz_compWalkSU.CP_58) fc None m1 (seg_rom psegsUS)).
End GzCompBodyU.


 
Lemma sbind_run : forall {A B} (m : ZIface.SM ZHooksS.zgS A) (f : A -> ZIface.SM ZHooksS.zgS B) gh a gh',
  m gh = Prog.MRet (a, gh') -> ZIface.sbind m f gh = f a gh'.
Proof. intros A B m f gh a gh' H. unfold ZIface.sbind. rewrite H. reflexivity. Qed.

Local Ltac sb H := apply GzZrC3.sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

 
Lemma gz_error_m_avail : forall g err msg al, gz_avail_in (gz_error_m g err msg al) = gz_avail_in g.
Proof.
  intros g err msg al. unfold gz_error_m.
  destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [| destruct al]|]; reflexivity.
Qed.

Lemma gz_error_h_avail : forall {G} (hk : ZHooksS.gzhooks G) (g : gzst) (err : Z) (msg : option (list Z)) (gh : G)
    (x : gzst) (gh' : G),
  GzErrorS.gz_error_h hk g err msg gh = Prog.MRet (x, gh') -> gz_avail_in x = gz_avail_in g.
Proof.
  intros G hk g err msg gh x gh' H. unfold GzErrorS.gz_error_h in H.
  apply GzZrC3.sbind_mret in H. destruct H as (u & gh1 & _ & H).
  destruct msg as [s|].
  - revert H. destruct (err =? Z_MEM_ERROR); intro H.
    + apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_avail.
    + apply GzZrC3.sbind_mret in H. destruct H as (r & gh2 & _ & H).
      apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_avail.
  - apply GzZrC3.sret_mret in H. destruct H as [-> _]. apply gz_error_m_avail.
Qed.

 
Lemma gz_init_avail_all : forall {G} (hk : ZHooksS.gzhooks G) (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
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
              eapply gz_error_h_avail; eassumption.
        -- sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
           eapply gz_error_h_avail; eassumption.
      * sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
        eapply gz_error_h_avail; eassumption.
  - sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn [snd].
    eapply gz_error_h_avail; eassumption.
Qed.

 
Definition ck (flush : Z) (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst * list Z) :=
  let '(r0, g1) := rg in
  if r0 =? -1 then ZIface.sret (-1, g1, [])
  else gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush.

Lemma ck_lfr : forall garb flush rg, GzRunFacts.gz_lfr garb (fun hk => ck flush rg hk).
Proof.
  intros garb flush [r g1]. unfold ck. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_comp_x].
Qed.

 
Lemma comp_init_seq : forall g flush d st (Q : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop) ms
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
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ck flush (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_comp_z g [] flush d) st Q ms.
Proof.
  intros g flush d st Q ms Q1 WW Hs0 FL SW Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
    as ([r g1] & gh1 & es & Erun & _ & Esch & Ecfg & Hev & Etk & Ent & _ & _ & SW1 & Hw).
  pose proof (GzZrC3.gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
  pose proof (GzZrC8mU.gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
  pose proof (gz_init_avail_all _ g _ _ _ Erun) as RAV. cbn [snd] in RAV.
  cbn [ZHooksS.gs_tick ZHooksS.gs0] in Hev.
  unfold GzWriteS.gz_comp_z.
  refine (GzZrC5U.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => ck flush rg hk)) d st Q ms _ _).
  { cbv beta. unfold gz_comp_x at 1. rewrite (proj2 (Z.eqb_eq _ _) Hs0). cbv iota.
    rewrite !(sbind_run _ _ _ _ _ Erun). unfold ck. cbv beta iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb]. unfold gz_comp_x.
      rewrite (proj2 (Z.eqb_neq (gz_size g1) 0) ltac:(rewrite (proj1 (R0 eq_refl)); pose proof (GzZrC8mU.wok_want g (proj1 WW)); lia)).
      reflexivity.
    - reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1. unfold ck. cbv iota zeta.
    destruct R01 as [E0 | E0]; subst r.
    - cbn [Z.eqb].
      destruct (GzCompRunPf.comp_x_nz g1 flush (gz_blks g1) WW1 FL
                  ltac:(rewrite (proj1 (R0 eq_refl)); pose proof (GzZrC8mU.wok_want g (proj1 WW)); lia)
                  (Permutation_refl _)
                  (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1)
        as (a' & gh' & es' & E' & _ & S' & C' & _).
      exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto.
    - eexists; eexists; split; [reflexivity| cbn; auto]. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, ck flush (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (ck_lfr ZHooksD.G0 flush (r, g1) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
           (fun rg hk => ck flush rg hk)
           d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Erun E2l Hi).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g1 es d1 st1 ms1 Hw R01 R0 RAV Hev Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

 
 
Definition cfr (j : list byte) (s9o s8o s7o s6o s5o s4o s3o s2o s1o s0o rao : word) : list cell :=
  [CB 8 j; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao].

#[local] Abbreviation WPOST := (GzWriteS.gz_w_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                 GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                 GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU).

Section CompGenU.
  Context {rc : runConstT}.

   
  Lemma cg_frame_kept : forall (sp tp : word) (lo : Z) (LBx : list blk) (X : Z -> Prop) (m m' : mem) (j : list byte)
      (s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word),
    ATOP <= lo -> lo + 96 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 -> tp = wz GzCallConcU.gzc_RATPU ->
    USpPres.rpres LBx (bv_unsigned sp + -96)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m m' ->
    (forall a, X a -> a < bv_unsigned sp + -96) ->
    rw_cells PS m (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    rw_cells PS m' (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  Proof.
    intros sp tp lo LBx X m m' j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra HAT Hlo HS Etp RP HX FR.
    pose proof (@ATOP_lo rc) as AL.
    assert (XS : forall a, GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a -> a < ATOP).
    { intros a H. destruct H as [H|[H|H]].
      - apply (GzCallConcU.gzc_tsys_belowU a). left. exact H.
      - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- Etp. exact H.
      - exact (proj2 (GzCallConcU.gzc_sched_belowU a H)). }
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
              (fun a => a < bv_unsigned sp + -96) m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (XS a Hx); lia])).
    - intros a Ha. change (Z.of_nat (cells_size (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))) with 96 in Ha. lia.
  Qed.

   
  Lemma comp_exit : forall (HP : mem -> DS -> list blk -> Z -> gzst -> Prop) (D T : Z) (m0 : mem) (st0 : PState)
      (d0 : DS) (LB LBL0 : list blk) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z) (g0 : gzst)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem) (Xk : Z -> Prop) (r : Z) (gF : gzst)
      (mF : mem) (stF : PState) (dF : DS) (LBLF : list blk) (fcF : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
      (F' : bvmap 5 word),
    GzZrC0U.ZCPRE D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 96 <= D ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
    GzZrC1U.ZCPOSTC (wz (bv_unsigned sp + -96)) tp LB LBL0 Xk lo m1 stF dF mF LBLF fcF B ->
    rw_cells PS mF (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    (forall a, Xk a -> gzfp (Lof d0 LBL0) p g0 a \/ bv_unsigned sp + -96 <= a < bv_unsigned sp) ->
    GzCallP.gz_bkeep d0 dF LBL0 (gzfp (Lof d0 LBL0) p g0) -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 dF LBL0 LBLF ->
    HP mF dF LBLF p gF ->
    evt PS (WPOST HP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0 ((r, gF), dF) stF)
      (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz r)
               x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
          F' (wz CU.CP_2d4) fcF None mF (seg_rom PS)).
  Proof.
    intros HP D T m0 st0 d0 LB LBL0 ra sp gp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1 Xk r gF mF stF
      dF LBLF fcF x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F'
      PRE HD MU1 WM1 CP FR HX BK LK HPF.
    destruct (GzZrC1bU.zcpre_mem D T m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE) as (MI0 & ST0 & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (_ & _ & _ & _ & HSPB & _). destruct XP as (_ & _ & _ & _ & HB47 & _).
    pose proof (SysStep.stk_lo_nonneg _ _ _ _ ST0) as LO0.
    assert (SPR : bv_unsigned sp <= 2^47) by lia.
    assert (Espk : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; lia).
    pose proof CP as CP0. destruct CP0 as [DPF _]. destruct DPF as (MIF & STF & _).
    rewrite Espk in STF.
    unfold cfr in FR.
    apply (CU.cp_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 mF F' fcF
             x1 gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz r) x20 x21 x22 x23 x24 x25 s10 s11
             x28 x29 x30 x31 MIF STF ltac:(lia) FR).
    intros STE. apply evt_done.
    rewrite (Z_to_bv_bv_unsigned sp).
    unfold GzWriteS.gz_w_post. cbv beta iota.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, F', fcF, mF, LBLF.
    split; [reflexivity|].
    split; [| split; [exact BK| split; [exact LK| exact HPF]]].
    apply (GzZrC9aU.zpost_wf D T m0 st0 d0 LB LBL0 ra sp (wz (bv_unsigned sp + -96)) tp fc0 fcF lo B m1 mF mF Xk
             (gzfp (Lof d0 LBL0) p g0) stF dF LBLF PRE).
    - rewrite Espk. lia.
    - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
    - exact WM1.
    - exact CP.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MIF.
    - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR) as STK.
      cbn [cells_size csize] in STK.
      replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
        with (bv_unsigned sp) in STK by lia.
      exact STK.
    - intros a Ha. rewrite Espk. exact (HX a Ha).
  Qed.

   
  Lemma cg_state_listed : forall m d (LBL : list blk) p g, GzZrC0U.ZWH m d LBL p g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL p g HW a Ha.
    pose proof HW as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    exists k. split; [exact Ik'| lia].
  Qed.

   
  Lemma cg_fp_listed : forall (d : DS) (LBL : list blk) p g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL p g a HS [Hp|(b & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

   
  Lemma cg_zwh_agree : forall (m m' : mem) (d : DS) (LBL : list blk) p (g : gzst), GzZrC0U.ZWH m d LBL p g ->
    Frame.wmono PS m m' -> (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) -> GzZrC0U.ZWH m' d LBL p g.
  Proof.
    intros m m' d LBL p g HW WM HA.
    destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    refine (conj Hmd (conj _ (conj Hhv (conj _ HIH)))).
    - exact (GzStateP.gzrep_agree PS DEFU INFU m m' (Lof d LBL) (Lof d LBL) p g
               GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep WM (fun _ _ => eq_refl) HA).
    - destruct Hwh as [W Hs]. split; [exact W|].
      intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split; [exact Ek|].
      apply (GzStateP.rw_cells_agree PS m m' _ _ RC WM).
      intros a Ha. apply HA. left. change (Z.of_nat (cells_size [GzStateP.c8 (GzStateP.gz_ptr_val (blk_addr k)
                                                                            (gz_next_in g))])) with 8 in Ha. lia.
  Qed.

   
  Lemma zpre_push96 : forall (Dz Tz D T : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list blk)
      (ra ra' sp tp : word) (fc : bv 32) (lo B : Z),
    GzZrC0U.ZCPRE Dz Tz m st d LB LBL ra sp tp fc lo B ->
    0 <= D -> D + 96 <= Dz -> 0 <= Tz -> DState.d_alloc_n d + T < 2^31 -> bv_unsigned ra' mod 2 = 0 ->
    Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1 -> Frame.wmono PS m m1 -> mem_inv PS m1 ->
    stk PS m1 lo (bv_unsigned sp - 96) ->
    GzZrC0U.ZCPRE D T m1 st d LB LBL ra' (wz (bv_unsigned sp - 96)) tp fc lo B.
  Proof.
    intros Dz Tz D T m m1 st d LB LBL ra ra' sp tp fc lo B PRE HD0 HD HTz HT Hra MU WM MI ST.
    destruct (GzZrC1bU.zcpre_mem Dz Tz m st d LB LBL ra sp tp fc lo B PRE) as (_ & _ & Hlo).
    pose proof (GzDpostSeqP.gz_call_pre_push PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
                  GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                  GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rauxv_frameU
                  GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
                  GzRpresLawsU.gz_tls_belowU
                  Dz Tz D 0 m m1 st d LB LBL ra ra' sp tp fc (bv_unsigned sp - 96) lo B PRE HD0 ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(replace (bv_unsigned sp - (bv_unsigned sp - 96)) with 96 by lia; reflexivity)
                  ltac:(lia) Hra MU WM MI ST) as P1.
    apply (GzZrC9aU.zpre_next D 0 D T m1 st d LB LBL ra' ra' _ tp fc lo B (fun _ => False) st d m1 LBL fc P1
             (GzZrC1bU.cpost_refl D 0 m1 st d LB LBL ra' _ tp fc lo B (fun _ => False) P1 HD0)
             (fun a H => False_ind _ H) (Z.le_refl D) Hra eq_refl eq_refl (Z.le_refl _) HT).
  Qed.

  Lemma cg_in_blks_app_l : forall (L1 L2 : list blk) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
  Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

  Lemma cg_sys_wf : forall D T m st (d : DS) LB LBL ra sp tp fc lo B, GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B [DP _]. destruct DP as (_ & _ & _ & _ & _ & SY & _).
    unfold sys_pre, sys_cells in SY.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assumption.
  Qed.

  Lemma cg_ra50_even : bv_unsigned (wz CU.CP_50) mod 2 = 0.
  Proof. vm_compute. reflexivity. Qed.

  Lemma cg_ret50 : ret_pc (wz CU.CP_50) = wz CU.CP_50.
  Proof. apply bv_eq. vm_compute. reflexivity. Qed.

  Lemma cg_wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
  Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

   
  Lemma cg_bkeep_comp : forall (d d1 d' : DS) (LB LBL LBL1 : list blk) (X Y : Z -> Prop),
    GzCallP.gz_bkeep d d1 LBL X ->
    (forall k, In k LBL -> In k LBL1 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d1 d' LBL1 Y ->
    (forall a, Y a -> X a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    GzCallP.gz_bkeep d d' LBL X.
  Proof.
    intros d d1 d' LB LBL LBL1 X Y BK0 LV BK1 FPY x e L0.
    destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
    destruct (BK1 x e Ld) as [Ld'|HY]; [left; exact Ld'| right].
    intros k Hk Eid a Ha.
    destruct (LV k Hk) as [HkL|HXk].
    - destruct (FPY a (HY k HkL Eid a Ha)) as [He|Hn]; [exact He|].
      exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
    - exact (HXk a Ha).
  Qed.

   
  Lemma comp_pro_w : forall (Q : machine_state -> Prop) (sp : word) (lo p size : Z) (m : mem) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv PS m -> stk PS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 ->
    0 < p -> p + 248 <= 2^64 -> p mod 8 = 0 -> -2^31 <= size < 2^31 -> (p + 248 <= lo \/ bv_unsigned sp <= p) ->
    rw_cells PS m (p + 40) [C4 (wz size)] ->
    (forall (m' : mem) (j : list byte),
       munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m' -> wmono PS m m' -> mem_inv PS m' ->
       stk PS m' lo (bv_unsigned sp + -96) ->
       rw_cells PS m' (bv_unsigned sp + -96)
         [CB 8 j; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt PS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 x4 x5 x6 x7 (wz p) x9 (wz size) x11 x12 x13 x14 x15 x16 x17
                         x11 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz CU.CP_44) fc None m' (seg_rom PS))) ->
    evt PS Q (MS (mkR x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                      x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrUS.f_gz_comp) fc None m (seg_rom PS)).
  Proof.
    intros. rewrite <- (Z_to_bv_bv_unsigned sp).
    eapply CU.cp_pro; eassumption.
  Qed.
End CompGenU.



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

 
Section GzCompGenU.
  Context {rc : runConstT}.
  Variables (D T Di Ti Db Tb : Z).
  Hypothesis HINITU : GzZrC0fU.ZINITU Di Ti.
  Hypothesis HBODYU : @zcomp_body_at5U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
    GzCallConcU.gzc_bmapU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
    GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U DEFU INFU Db Tb.
  Hypothesis HB : 0 <= Di /\ Di + 96 <= D /\ 0 <= Db /\ Db <= D /\ 0 <= Ti /\ Ti <= T /\ 0 <= Tb /\ 7 + Tb <= T.

  Theorem zcomp_at5_generalU : GzZrC0fU.ZCOMPU D T.
  Proof using HB HBODYU HINITU.
    destruct HB as (HDi0 & HDi & HDb0 & HDb & HTi0 & HTi & HTb0 & HTb).
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g flush ext lo B Ha0 Ha1 HFL HW HE1 HE2 PRE.
    assert (Ea0 : a0 = wz p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    change (GzZrC0U.ZWH m d LBL p g) in HW.
    change (GzZrC0U.ZCPRE D T m st d LB LBL ra sp tp fc lo B) in PRE.
    pose proof HW as (Hmd & Hrep & Hhv & Hwh & HIH).
    pose proof Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        HS & Hc & L1 & L2 & L3 & L4 & Hr & _).
    destruct (GzZrC1bU.zcpre_mem D T m st d LB LBL ra sp tp fc lo B PRE) as (MI & ST & Hlo).
    pose proof PRE as [DP XP]. destruct DP as (RH & LR0 & ND0 & _ & HSPB & _ & _ & _ & HAT & _).
    destruct XP as (Etp & HSP16 & Hra & _ & HB47 & _ & _ & _ & Han & Hbud & _ & IDS0).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof HS as (k & Ek & Eka & Hks).
    pose proof HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (_ & _ & Hbel).
    pose proof (GzZrC0fU.zwh_ptrU D T m st d LB LBL ra sp tp fc lo B p g HW PRE) as HPTR.
    assert (P8 : p mod 8 = 0).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH
                    ltac:(apply in_or_app; right; exact Ik')) as (_ & A16 & _).
      clear - A16 Eka. lia. }
    assert (Hp : 0 < p) by (clear - Eka Hpos; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - Eka Hks Hbel AH; lia).
    assert (HLO : 0 <= lo) by (clear - HAT AL; lia).
    assert (HLS : lo + 96 <= bv_unsigned sp) by (clear - Hlo HDi HDi0; lia).
    assert (HSH : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (PSP : p + 248 <= lo) by (clear - Eka Hks Hbel HAT; lia).
    pose proof (GzWalkKitP.gzk_cells_nth PS m p _ 7 Hc ltac:(cbn; lia)) as C40.
    cbn [GzStateP.gz_cells firstn nth cells_size csize GzStateP.c4 GzStateP.c8] in C40.
    cbn [Nat.add] in C40.
    pose proof (proj1 (proj1 Hwh)) as WK.
    assert (HSR : -2^31 <= gz_size g < 2^31).
    { unfold gz_wok in WK. destruct WK as (_ & HW8 & HW2 & _ & _ & _ & _ & _ & HZ0 & HNZ).
      destruct (Z.eq_dec (gz_size g) 0) as [E0|E0]; [rewrite E0; lia|].
      destruct (HNZ E0) as (Eszw & _). clear - Eszw HW8 HW2. lia. }
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0 | Hsn].
    -  
      pose proof WK as WK'. unfold gz_wok in WK'.
      destruct WK' as (_ & HW8 & HWw2 & _ & _ & _ & _ & _ & HSZ0 & _).
      destruct (HSZ0 Hs0) as (Ein & Eout & _ & Eav).
      assert (Eext : ext = []) by (apply HE2; right; exact Eav). subst ext.
      pose proof (proj1 Hwh) as WW.
      pose proof (cg_sys_wf D T m st d LB LBL ra sp tp fc lo B PRE) as SW.
      pose proof (cg_state_listed m d LBL p g HW) as HSL.
      assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a /\ a < ATOP).
      { intros a Ha. destruct (cg_fp_listed d LBL p g a HSL Ha) as (k0 & Hk0 & Hka).
        destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k0 RH ltac:(apply in_or_app; right; exact Hk0))
          as (H0 & _ & H2).
        clear - Hka H0 H2. lia. }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g [] flush d) st
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (comp_pro_w _ sp lo p (gz_size g) m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 MI ST ltac:(lia) Hp ltac:(lia) P8 HSR (or_introl PSP) C40).
      intros m1 j MU1 WM1 MI1 ST1 FR1.
      rewrite Hs0.
      apply (CU.cp_sz0 _ p m1 F fc ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6).
      apply evt_done.
      assert (HW1 : GzZrC0U.ZWH m1 d LBL p g).
      { apply (cg_zwh_agree m m1 d LBL p g HW WM1). intros a Ha.
        destruct (FPB a Ha) as (H0 & H2).
        apply MU1. rewrite (cg_wa_val a ltac:(clear - H0 H2 AH; lia)). cbn [outside].
        split; [clear - H2 HAT HLS; lia| exact I]. }
      assert (PREI : GzZrC0U.ZCPRE Di Ti m1 st d LB LBL (wz CU.CP_50) (wz (bv_unsigned sp + -96)) tp fc lo B).
      { replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
        apply (zpre_push96 D T Di Ti m m1 st d LB LBL ra _ sp tp fc lo B PRE HDi0 HDi ltac:(lia)
                 ltac:(clear - Hbud HTi; lia) cg_ra50_even).
        - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact MU1.
        - exact WM1.
        - exact MI1.
        - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact ST1. }
      apply (comp_init_seq g flush d st _ _
               (WPOST GzZrC0U.ZWH (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp (wz p) s1 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  LB LBL lo B p m1 g d) WW Hs0 HFL SW).
      { exact (HINITU (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 (wz p) a1 a2 a3 a4 a5 a6 a7 a1
                 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g lo B ltac:(apply unsigned_lit; lia)
                 HPTR HW1 Hs0 PREI). }
      intros r g1 es d1 st1 ms1 WR R01 R0 RAV EV NT ALN ESC ECF SW1 Q1H.
      unfold GzWriteS.gz_w_post in Q1H. cbv beta iota in Q1H.
      destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m2
                       & LBL2 & Ems & CPI & BKI & LKI & HW2).
      subst ms1. rewrite cg_ret50.
      pose proof WR as (WW1 & PW & ESELF & _). cbn [snd] in WW1, PW, ESELF.
      assert (Espk : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96) by (apply unsigned_lit; lia).
      pose proof CPI as CPI0. destruct CPI0 as [DPI [_ [NDI IDI]]].
      destruct DPI as (MI2 & ST2 & _ & RH2 & LR2 & RP2 & _ & _ & _ & LV2).
      rewrite Espk in ST2, RP2.
      assert (FR2 : rw_cells PS m2 (bv_unsigned sp + -96) (cfr j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
      { apply (cg_frame_kept sp tp lo (LB ++ LBL) (gzfp (Lof d LBL) p g) m1 m2 j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                 HAT HLS HSH Etp RP2).
        - intros a Ha. destruct (FPB a Ha) as (_ & H2). clear - H2 HAT HLS. lia.
        - exact FR1. }
      assert (TK : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7).
      { rewrite ALN. unfold GzRunFacts.gz_tick_end.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - Han Hbud NT HTb HTb0; lia).
        clear - NT. lia. }
      assert (MU1' : Frame.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1)
        by (replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact MU1).
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                                        (fun hk => ck flush (r, g1) hk) d1) st1
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      destruct R01 as [Er | Er]; subst r.
      +  
        apply (CU.cp_iok _ 0 m2 F' fc' (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz p) s1 a1' a2' a3'
                 a4' a5' a6' a7' a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ltac:(lia) ltac:(lia)).
        apply evt_done.
        destruct (R0 eq_refl) as (Esz1 & _).
        assert (Hsn1 : gz_size g1 <> 0) by (rewrite Esz1; clear - HW8; lia).
        rewrite Eav in RAV.
        refine (GzZrC5U.zliftS_run_eq _ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] flush)
                  d1 st1 _ _ _ _); [reflexivity|].
        assert (CPsp : GzZrC1U.ZCPOSTC sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st1 d1 m2 LBL2 fc' B).
        { apply (GzZrC9aU.zpost_wf D T m st d LB LBL ra sp (wz (bv_unsigned sp + -96)) tp fc fc' lo B m1 m2 m2
                   (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g) st1 d1 LBL2 PRE).
          - rewrite Espk. lia.
          - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [lia| exact I].
          - exact WM1.
          - exact CPI.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI2.
          - rewrite Espk. pose proof (Frame.stk_of_rw_cells _ _ _ _ FR2) as STK.
            cbn [cfr cells_size csize] in STK.
            replace (bv_unsigned sp + -96 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0)))))))))))))
              with (bv_unsigned sp) in STK by lia.
            exact STK.
          - intros a Ha. left. exact Ha. }
        assert (PREB : GzZrC0U.ZCPRE Db Tb m2 st1 d1 LB LBL2 ra sp tp fc' lo B).
        { apply (GzZrC9aU.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (gzfp (Lof d LBL) p g) st1 d1 m2 LBL2 fc'
                   PRE CPsp).
          - intros a Ha. exact (cg_in_blks_app_l LB LBL a (cg_fp_listed d LBL p g a HSL Ha)).
          - exact HDb.
          - exact Hra.
          - exact ESC.
          - exact ECF.
          - exact (proj1 TK).
          - clear - TK Hbud HTb. lia. }
        pose proof (GzZrC9hU.zwh_blks m2 d1 LBL2 p g1 HW2) as (NDO & INC).
        assert (HB1 := HBODYU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz CU.CP_50) t0' t1' t2' s1 (wz 0)
                   a1' a2' a3' a4' a5' a6' a7' a1 (wz (-1)) s4 s5 s6 s7 s8 s9 t3' t4' t5' t6'
                   F' fc' m2 m2 j st1 d1 LB LBL2 p g1 flush [] lo B Ha1 HFL HW2 Hsn1 eq_refl PREB
                   (Frame.munch_refl _ _) (wmono_refl _ _) MI2 ST2 FR2).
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
          exact (GzZrC5dU.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b Han ltac:(clear - NT Hbud HTb HTb0; lia) EV Hb). }
        assert (FPY : forall a, gzfp (Lof d1 LBL2) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a).
        { intros a Ha.
          destruct (GzFpResultU.gz_fp_keepU st1 d d1 LB LBL LBL2 m2 p g g1 (gzfp (Lof d LBL) p g) RH2 LR0 ND0 LR2 NDI
                      LV2 BKI IDS0 ESELF BREL a Ha) as [H1|[H1|H1]];
            [left; exact H1| left; exact H1| right; exact H1]. }
        split; [| split; [| split]].
        * apply (GzZrC1U.cpost_shrink sp tp LB LBL LBL' (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) lo B m m' st' d'
                   fc'' (GzZrC1U.cpost_trans sp tp LB LBL LBL2 LBL' _ _ lo B m m2 m' st1 st' d1 d' fc' fc'' CPsp CPB)).
          intros a Ha. destruct (FPY a Ha) as [He|Hn]; [left; exact He| right]. split.
          -- apply (GzRpresFreshU.gz_rclient_freshU st1 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a RH2).
             ++ exact (cg_in_blks_app_l LB LBL2 a (cg_fp_listed d1 LBL2 p g1 a (cg_state_listed m2 d1 LBL2 p g1 HW2) Ha)).
             ++ exact Hn.
             ++ destruct (cg_fp_listed d1 LBL2 p g1 a (cg_state_listed m2 d1 LBL2 p g1 HW2) Ha) as (k0 & Hk0 & Hka).
                destruct (GzCallConcU.gzc_rheap_belowU st1 (LB ++ LBL2) m2 k0 RH2
                            ltac:(apply in_or_app; right; exact Hk0)) as (_ & _ & H2).
                clear - Hka H2 HAT HLS. lia.
          -- intros HL. apply Hn. exact (cg_in_blks_app_l LB LBL a HL).
        * exact (cg_bkeep_comp d d1 d' LB LBL LBL2 (gzfp (Lof d LBL) p g) (gzfp (Lof d1 LBL2) p g1) BKI LV2 BKB FPY).
        * assert (NDL2 : List.NoDup (map blk_id LBL2)).
          { pose proof (GzBmapLawsInstP.rheap_nodup_U st1 (LB ++ LBL2) m2 RH2) as NDA.
            rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
          exact (GzKeepSeqP.gz_lkeep_trans d d1 d' LBL LBL2 LBL' LKI LKB OK (proj1 IDS0) (proj1 TK) LR0 LR2 NDL2).
        * assert (AVg : gz_avail_in g' <= gz_avail_in g) by (clear - AV' RAV Eav; lia).
          hp_tree WHc' (STR' HW2) AVg Ein Eout Hs0.
      +  
        apply (CU.cp_ierr _ m2 F' fc' (wz CU.CP_50) (wz (bv_unsigned sp + -96)) gp tp t0' t1' t2' (wz p) s1 a1' a2' a3'
                 a4' a5' a6' a7' a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6').
        apply evt_done.
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (-1, g1, []) d1 st1 _ _)).
        unfold DslMonad.retD. apply implM_ret.
        unfold GzWriteS.gz_c_post_c. cbv beta iota.
        apply (comp_exit _ D T m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j m1
                 (gzfp (Lof d LBL) p g) (-1) g1 m2 st1 d1 LBL2 fc' (wz CU.CP_50) t0' t1' t2' (wz p) s1 (wz (-1))
                 a1' a2' a3' a4' a5' a6' a7' a1 s4 s5 s6 s7 s8 s9 t3' t4' t5' t6' F'
                 PRE ltac:(lia) MU1' WM1 CPI FR2 (fun a Ha => or_introl Ha) BKI LKI).
        assert (AVg : gz_avail_in g1 <= gz_avail_in g) by (clear - RAV; lia).
        pose proof (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW2) as HW2c.
        hp_tree HW2c HW2 AVg Ein Eout Hs0.
    -  
      assert (Eext : ext = []).
      { apply HE2. unfold gz_wok in WK. destruct WK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HNZ).
        destruct (HNZ Hsn) as (_ & _ & NIC & _).
        destruct NIC as [(AV0 & _)|(q & NIQ & _)]; [right; exact AV0| left; intros a E; congruence]. }
      subst ext.
      assert (PREb : GzZrC0U.ZCPRE Db Tb m st d LB LBL ra sp tp fc lo B).
      { exact (GzZrC9aU.zpre_next D T Db Tb m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m LBL fc PRE
                 (GzZrC1bU.cpost_refl D T m st d LB LBL ra sp tp fc lo B (fun _ => False) PRE ltac:(lia))
                 (fun a H => False_ind _ H) HDb Hra eq_refl eq_refl (Z.le_refl _) ltac:(clear - Hbud HTb HTb0; lia)). }
      apply (implM_evt PS _ _ _ (fun ms' => implM PS (GzWriteS.gz_comp_z g [] flush d) st
                                         (GzWriteS.gz_c_post_c PS GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                                            GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
                                            GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                                            DEFU INFU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                                         ms')); [| intros ms' H; exact H].
      apply (comp_pro_w _ sp lo p (gz_size g) m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 MI ST ltac:(lia) Hp ltac:(lia) P8 HSR (or_introl PSP) C40).
      intros m' j MU WM MI' ST' FR.
      apply (CU.cp_sznz _ (gz_size g) m' F fc ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 a1 a2 a3 a4 a5 a6
               a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HSR Hsn).
      apply evt_done.
      exact (HBODYU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 s1 (wz (gz_size g))
               a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 F fc m m' j st d LB LBL p g flush [] lo B
               Ha1 HFL HW Hsn eq_refl PREb MU WM MI' ST' FR).
  Qed.
End GzCompGenU.
