(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzErrorRun GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSeqDP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlAU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

 
Lemma fl_sbind_mret : forall {G A B} (m : ZIface.SM G A) (k : A -> ZIface.SM G B) (gh : G) (b : B) (gh' : G),
  ZIface.sbind m k gh = Prog.MRet (b, gh') -> exists a gh1, m gh = Prog.MRet (a, gh1) /\ k a gh1 = Prog.MRet (b, gh').
Proof.
  intros G A B m k gh b gh' H. unfold ZIface.sbind in H.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E; cbn [Prog.mbind fst snd] in H; try discriminate.
  exists a, gh1. split; [reflexivity| exact H].
Qed.

 
Lemma callee_seq : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (jj : Z) (own : list N) (R : A -> list N -> Prop) (d : DS) (st : PState)
    (Q1 : A * DS -> PState -> machine_state -> Prop) (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a HK gh = Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                   /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1,
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 (a, d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 n jj own R d st Q1 Q ms RUN LFR TOT SW Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms
           Erun E2l Hi).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

 
Lemma callee_seq_k : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop) (d : DS) (st : PState)
    (Q1 : A * DS -> PState -> machine_state -> Prop) (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a HK gh = Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                   /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1,
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.

 
Lemma zero_loop_res : forall f first g gh r g' gh',
  zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f first g gh = Prog.MRet ((r, g'), gh') -> r = 0 \/ r = -1.
Proof.
  induction f as [|f IH]; intros first g gh r g' gh' H; cbn [zero_loop] in H.
  - unfold ZIface.sret in H. injection H as Er _ _. left. lia.
  - cbv zeta in H. apply fl_sbind_mret in H. destruct H as ([r1 g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (r1 =? -1).
    + unfold ZIface.sret in H. injection H as Er _ _. right. lia.
    + destruct (_ =? 0).
      * unfold ZIface.sret in H. injection H as Er _ _. left. lia.
      * exact (IH false _ _ r g' gh' H).
Qed.

Lemma zero_m_res : forall g gh r g' gh',
  gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh = Prog.MRet ((r, g'), gh') -> r = 0 \/ r = -1.
Proof.
  intros g gh r g' gh' H. unfold gz_zero_m in H.
  apply fl_sbind_mret in H. destruct H as ([r0 g0] & gh0 & E0 & H). cbv beta iota in H.
  destruct (r0 =? -1).
  - unfold ZIface.sret in H. injection H as Er _ _. right. lia.
  - apply fl_sbind_mret in H. destruct H as ([r1 g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (r1 =? -1).
    + unfold ZIface.sret in H. injection H as Er _ _. right. lia.
    + exact (zero_loop_res _ _ _ _ r g' gh' H).
Qed.

 
Definition K1 {G} (g1 : gzst) (flush : Z) (hk : ZHooksS.gzhooks G) : ZIface.SM G (Z * gzst) :=
  if (flush <? 0) || (ZW_FINISH <? flush) then ZIface.sret (ZW_STREAM_ERROR, g1)
  else
    ZIface.sbind (if gz_skip g1 =? 0 then ZIface.sret (0, g1)
                  else gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) (fun p =>
      let '(r, g2) := p in
      if negb (gz_skip g1 =? 0) && (r =? -1) then ZIface.sret (gz_err g2, g2)
      else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush) (fun p3 =>
             let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3))).

 
Lemma flush_m_go : forall g flush gh,
  (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = false ->
  GzFlushM.gzflush_m HK g flush gh
  = ZIface.sbind (GzErrorS.gz_msg_free_h HK g) (fun _ => K1 (GzFlAU.gz_err0U g) flush HK) gh.
Proof.
  intros g flush gh B. unfold GzFlushM.gzflush_m. rewrite B.
  unfold GzErrorS.gz_error_h at 1. unfold GzErrorS.gz_msg_free_h at 1 2.
  destruct (gz_msg_freed g) as [b|].
  - cbn [ZHooksS.gh_free ZHooksS.hooksS]. unfold ZHooksS.tramp_free, ZIface.sbind, ZIface.sret. reflexivity.
  - unfold ZIface.sbind, ZIface.sret. reflexivity.
Qed.

Lemma K1_lfr : forall g1 flush, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => K1 g1 flush hk).
Proof.
  intros g1 flush. unfold K1.
  destruct ((flush <? 0) || (ZW_FINISH <? flush)); [apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind.
  - destruct (gz_skip g1 =? 0); [apply GzRunFacts.gz_lfr_ret|].
    exact (proj1 (proj2 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g1 0 0 [] 0)))).
  - intros [r g2]. cbv beta iota.
    destruct (negb (gz_skip g1 =? 0) && (r =? -1)); [apply GzRunFacts.gz_lfr_ret|].
    apply GzRunFacts.gz_lfr_bind.
    + exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g2 flush 0 [] 0))).
    + intros [r3 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret.
Qed.

 
Lemma K1_run : forall g1 flush gh, GzWriteRun.gz_wokw g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, K1 g1 flush HK gh = Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros g1 flush gh W1 SW. unfold K1.
  destruct ((flush <? 0) || (ZW_FINISH <? flush)) eqn:F.
  { eexists _, gh. split; [reflexivity| split; reflexivity]. }
  assert (HF : 0 <= flush <= 5).
  { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
    unfold ZW_FINISH in F2. lia. }
   
  assert (TAIL : forall g2 gh2, GzWriteRun.gz_wokw g2 -> SysState.sys_wf (ZHooksS.gs_sys gh2) ->
            exists b gh3,
              ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 flush)
                (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh2 = Prog.MRet (b, gh3)
              /\ ZHooksS.gs_sched32 gh3 = ZHooksS.gs_sched32 gh2 /\ ZHooksS.gs_cfg gh3 = ZHooksS.gs_cfg gh2).
  { intros g2 gh2 W2 SW2.
    destruct (GzCompRunPf.gz_comp_run_L g2 flush W2 HF gh2 SW2)
      as ([r3 g3] & gh3 & es3 & E3 & _ & S3 & C3 & _).
    exists (gz_err g3, g3), gh3. unfold ZIface.sbind. rewrite E3. cbn [Prog.mbind].
    split; [reflexivity| split; assumption]. }
  destruct (gz_skip g1 =? 0) eqn:SK.
  - cbn [negb andb]. unfold ZIface.sbind at 1, ZIface.sret at 1. cbn [Prog.mbind].
    exact (TAIL g1 gh W1 SW).
  - assert (HS : 0 < gz_skip g1).
    { destruct W1 as [Wk _]. unfold gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
      apply Z.eqb_neq in SK. lia. }
    destruct (GzCompRunPf.gz_zero_run_fine g1 W1 HS gh SW)
      as ([r g2] & gh2 & es & E2 & _ & S2 & C2 & _ & _ & _ & _ & _ & SW2 & (W2 & _)).
    cbn [snd] in W2.
    unfold ZIface.sbind at 1. rewrite E2. cbn [Prog.mbind negb andb fst snd].
    destruct (r =? -1).
    + eexists _, gh2. split; [reflexivity| split; assumption].
    + destruct (TAIL g2 gh2 W2 SW2) as (b & gh3 & E3 & S3 & C3).
      exists b, gh3. split; [exact E3| split; [rewrite S3; exact S2| rewrite C3; exact C2]].
Qed.
