(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSeqDP GzKeepSeqP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).

Lemma callee_seq_ke : forall (segs : list Segment) {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A)
    (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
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
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1 (gh1 : ZHooksS.zgS),
     m1 HK (ZHooksS.gs0 d) = Prog.MRet (a, gh1) ->
     DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
     map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay es (map fst (DState.d_blocks d)) ->
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros segs A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free segs _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0 ZHooksS.gs_log]
    in Esch, Ecfg, Etk, SW1, EOK, Elog.
  rewrite app_nil_r in Elog.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free segs _ _ ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt Eids.
  rewrite Elog, rev_involutive in Eids.
  apply (HC a1 es d1 st1 ms1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) Erun
           ltac:(rewrite Edt; reflexivity) Eids HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.
