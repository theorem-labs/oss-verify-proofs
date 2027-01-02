(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Section ZliftSeqCRT.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DSp := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GHp := (ZHooksS.gzhooks ZHooksS.zgS).

  Lemma zliftS_seq_cRT : forall (segs : list Segment) A B garb (m1 : GHp -> ZIface.SM ZHooksS.zgS A)
      (m2 : A -> GHp -> ZIface.SM ZHooksS.zgS B) (d : DSp) (s : St)
      (Q1 : A * DSp -> St -> machine_state -> Prop) (Q : B * DSp -> St -> machine_state -> Prop) (ms : machine_state),
    (forall gh a gh', m1 (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh') ->
       ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh) ->
    (forall a, GzRunFacts.gz_lfr garb (m2 a)) ->
    (forall a gh', m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a, gh') -> GzRunS.gz_totalS garb (m2 a)) ->
    (forall a gh b gh', m2 a (ZHooksS.hooksS garb) gh = Prog.MRet (b, gh') ->
       ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh) ->
    implM segs (ZHooksS.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 gh1, m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a1, gh1) ->
       forall d1 s1 ms1, DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = DState.d_sched32 d ->
       DState.d_cfg d1 = DState.d_cfg d -> Q1 (a1, d1) s1 ms1 ->
       implM segs (ZHooksS.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    implM segs (ZHooksS.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof.
    intros segs A B garb m1 m2 d s Q1 Q ms K1 LFR TOT K2 H1 HC.
    destruct (m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1.
    - pose proof (TOT a1 g1 eq_refl) as TOT1.
      destruct g1 as [t1 sc1 cf1 s1 e1 l1].
      destruct (K1 _ _ _ E1) as [Hsc Hcf]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs0] in Hsc, Hcf. subst sc1 cf1.
      destruct (TOT1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) eq_refl) as (a2 & g2 & E2 & _).
      destruct g2 as [t2 sc2 cf2 s2 e2 l2].
      destruct (K2 _ _ _ _ E2) as [Hsc2 Hcf2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in Hsc2, Hcf2. subst sc2 cf2.
      assert (E2l : forall l, m2 a1 (ZHooksS.hooksS garb) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                              = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l)))
        by (intros l; exact (LFR a1 _ _ _ E2 l)).
      assert (E : (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) (ZHooksS.hooksS garb) (ZHooksS.gs0 d)
                  = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l1))).
      { cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (E2l l1). }
      apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs B garb _ d a2 _ s Q ms E)). cbn [ZHooksS.gs_log].
      rewrite rev_app_distr. apply ZcLift.replayD_app.
      apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m1 d a1 _ s Q1 ms E1)) in H1.
      cbn [ZHooksS.gs_log] in H1.
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H1|].
      intros u D' s' ms' (S1 & S2 & S3) H'.
      apply ZcLift.implMD_modify_r in H'.
      assert (HE : evt segs (Q1 (a1, ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D') s')
                     ms') by exact H'.
      eapply implM_evt; [exact HE|]. intros ms1 HQ.
      destruct (ZliftSKitP.zexit_fields (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D')
        as (_ & _ & FA & _ & FS & FC & _).
      assert (FS' : DState.d_sched32
                      (ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D')
                    = DState.d_sched32 d) by (rewrite FS; exact S1).
      assert (FC' : DState.d_cfg (ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D')
                    = DState.d_cfg d) by (rewrite FC; exact S2).
      specialize (HC a1 _ eq_refl _ _ _ FA FS' FC' HQ).
      assert (E2' : m2 a1 (ZHooksS.hooksS garb)
                      (ZHooksS.gs0 (ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D'))
                    = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 l2)).
      { pose proof (E2l []) as E20. rewrite app_nil_r in E20.
        change (ZHooksS.gs0 (ZliftSKitP.zexit (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) D'))
          with (ZHooksS.mkGS t1 (DState.d_sched32 D') (DState.d_cfg D') s1 e1 []).
        rewrite S1, S2. exact E20. }
      apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs B garb (m2 a1) _ _ _ s' Q ms1 E2')) in HC.
      apply (ZliftSKitP.replayD_zexit dmalloc dfree segs (rev l2) a2
               (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1)
               (ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l1)) D').
      exact HC.
    - unfold ZHooksS.zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
    - unfold ZHooksS.zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
    - unfold ZHooksS.zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
  Qed.
End ZliftSeqCRT.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Section CpreDepth.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

  Lemma cpre_depth : forall (D TICKS D' TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z),
    D' <= D -> TICKS' <= TICKS -> cpre D TICKS m st d LB LBL ra sp tp fc lo B -> cpre D' TICKS' m st d LB LBL ra sp tp fc lo B.
  Proof using.
    intros D TICKS D' TICKS' m st d LB LBL ra sp tp fc lo B HD HT
      ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & (HERR & EAP1 & EAP2) & HSCH & HATOP & HBRK) &
       (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    split.
    - refine (conj HR (conj HL (conj HND (conj HAUX (conj HSPB (conj _ (conj _ (conj HSCH (conj HATOP HBRK))))))))).
      + refine (conj HSYS (conj HSTK (conj _ (conj HMI (conj _ HTP))))); lia.
      + refine (conj HERR (conj _ EAP2)); lia.
    - refine (conj HTPe (conj HSP16 (conj HRA (conj HFRM (conj HB47 (conj HPRL (conj HLOC (conj HS32 (conj HAN
               (conj _ (conj HCFG HIDS))))))))))); lia.
  Qed.
End CpreDepth.

 
 
 
Section GzRepOpen.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma gzrep_agree_open : forall (m m' : mem) (L L' : N -> option block) (p : Z) (g : gzst),
    gz_msg g = GzNoMsg -> gz_in g = None -> gz_out g = None -> gz_strm g = GzNoStrm ->
    GzStateP.gzrep psegsS gz_defrep gz_infrep m L p g ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    DrvAgree.magree psegsS (GzStateP.gzfp L p g) m m' ->
    GzStateP.gzrep psegsS gz_defrep gz_infrep m' L' p g.
  Proof using.
    intros m m' L L' p g EM EI EO ES (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
      zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) HL MA.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m m' p _ MA Hc). intros a Hr2. left.
      cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in Hr2. lia. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
      assert (EP : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
      split; [destruct Hpb as (k & Hk & HA & Hn); exists k; rewrite (HL _ EP); auto|].
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (DrvAgree.rw_cells_magree psegsS _ m m' pa _ MA Hpc). intros a Hr2.
        right. exists (gz_path_blk g), k. split; [exact EP|].
        split; [exact (GzStateP.owned_not_self L g p _ Hap Hs (GzStateP.in_owned_path g))|].
        split; [exact Hk|]. cbn [cells_size csize] in Hr2. lia. }
      split; [unfold GzStateP.msg_ok in *; rewrite EM in *; exact Hmsg|].
      split; [intros _; unfold GzStateP.buf_ok; rewrite EI, EO; split; exact I|].
      unfold GzStateP.gz_strm_ok; rewrite ES; exact I. }
    split; [exact Hb|]. split; [exact Hm|].
    intros b0 k H0 Hk. rewrite (HL b0 (or_intror H0)) in Hk. exact (Hap b0 k H0 Hk).
  Qed.
End GzRepOpen.
