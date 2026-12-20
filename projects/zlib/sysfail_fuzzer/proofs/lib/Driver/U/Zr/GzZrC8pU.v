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
  GzWriteRun GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS ZliftSKitP ZliftSeqDP GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC4cU GzZrC5U GzZrC8mU GzZrC0dU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3 GzZrC4.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

 
Lemma zero_init_seq4 : GzZrC0U.CNZ_stmt -> forall g d st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup (gz_blks g) -> incl (gz_blks g) (map fst (DState.d_blocks d)) ->
  List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 7 <= 2^32 ->
  implM PS (GzWriteS.gz_init_z g d) st Q1 ms ->
  (forall r g1 es d1 st1 ms1,
     GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) ->
     GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     (r = 0 \/ r = -1) ->
     (r = 0 -> gz_size g1 = gz_want g /\ gz_skip g1 = gz_skip g) ->
     Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g1), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzZrC8mU.zk1 (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_zero_z g d) st Q ms.
Proof.
  intros CNZ g d st Q ms Q1 WW Hs0 SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
    as ([r g1] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hw).
  assert (EL' : ZHooksS.gs_log gh1 = rev es)
    by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) 7 d (gz_blks g)
                st Q1 ms (r, g1) gh1 es Erun EL' EV Ent NDO INC ND LT T0 TR Hi) as Hi'.
  pose proof (GzZrC3.gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
  pose proof (GzZrC8mU.gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
  pose proof (GzZrC8mU.wok_want g (proj1 WW)) as HWt.
  unfold GzWriteS.gz_zero_z.
  refine (GzZrC5U.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => GzZrC8mU.zk1 rg hk)) d st Q ms
            _ _).
  { cbv beta. rewrite GzZrC8mU.zero_m_eq. rewrite Hs0. reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, GzZrC8mU.zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1.
    destruct (GzZrC8mU.zk1_run CNZ (r, g1) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW1
                ltac:(cbn [fst snd]; intros Hr; destruct R01 as [E0|E0];
                      [rewrite (proj1 (R0 E0)); lia| exact (False_ind _ (Hr E0))]) SW1)
      as (a' & gh' & E' & S' & C').
    exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, GzZrC8mU.zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (GzZrC8mU.zk1_lfr ZHooksD.G0 (r, g1) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
           (fun rg hk => GzZrC8mU.zk1 rg hk)
           d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
  apply (HC r g1 es d1 st1 ms1 Hw EV OK R01 R0 Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

 
Lemma zero_comp0_seq4 : GzZrC0U.CNZ_stmt -> GzZrC0dU.F2G8_stmt -> forall g1 d st
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g1 -> 8 <= gz_size g1 -> gz_avail_in g1 <> 0 ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup (gz_blks g1) -> incl (gz_blks g1) (map fst (DState.d_blocks d)) ->
  List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 <= 2^32 ->
  implM PS (GzWriteS.gz_comp_z g1 [] ZW_NO_FLUSH d) st Q1 ms ->
  (forall r g2 ext' es d1 st1 ms1,
     GzZrC0U.cm_rel g1 (gz_blks g1) (r, g2) (GzRunS.gz_kept (gz_blks g1) es) ->
     GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g1) [] es ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Z.of_nat (GzRunS.gz_ntick es) <= GzZrC0U.ntz (r, g2) ->
     (r = 0 -> gz_avail_in g2 = 0) ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g2, ext'), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzZrC8mU.zk3 (r, g2) hk) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzZrC8mU.zk2 g1 hk) d) st Q ms.
Proof.
  intros CNZ F2G8 g1 d st Q ms Q1 WW Hs8 Hav SW NDO INC ND LT T0 TR Hc HC.
  assert (Hs : gz_size g1 <> 0) by (clear - Hs8; lia).
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (CNZ g1 ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) Hs (Permutation_refl _)
              (ZHooksS.gs0 d) SW0)
    as ([r g2] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hcm).
  assert (Ent1 : Z.of_nat (GzRunS.gz_ntick es) <= 1)
    by (pose proof Ent as E'; unfold GzZrC0U.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
  assert (DR : r = 0 -> gz_avail_in g2 = 0).
  { intros Hr0. exact (F2G8 g1 (ZHooksS.gs0 d) (r, g2) gh1 WW Hs8 SW0 Erun Hr0). }
  unfold gz_comp_m in Erun. apply GzZrC3.sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
  destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply GzZrC3.sret_mret in Eret. destruct Eret as [Erg Egh].
  injection Erg as <- <-. subst ghx.
  assert (EL' : ZHooksS.gs_log gh1 = rev es)
    by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH) 1 d (gz_blks g1)
                st Q1 ms (r, g2, e') gh1 es Ex EL' EV Ent1 NDO INC ND LT T0 TR Hc) as Hc'.
  refine (GzZrC5U.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
                         (fun x => let '(r0, g0, _) := x in GzZrC8mU.zk3 (r0, g0) hk)) d st Q ms _ _).
  { cbv beta. unfold GzZrC8mU.zk2. rewrite (proj2 (Z.eqb_neq _ _) Hav). cbv iota.
    unfold gz_comp_m, ZIface.sbind. rewrite Ex. reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, GzZrC8mU.zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hcm as (WW2 & _ & (_ & Es2 & _) & _). cbn [snd] in WW2, Es2.
    destruct (GzZrC8mU.zk3_run CNZ (r, g2) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW2
                ltac:(cbn [snd]; rewrite Es2; exact Hs) SW1) as (a' & gh' & E' & S' & C').
    exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, GzZrC8mU.zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (GzZrC8mU.zk3_lfr ZHooksD.G0 (r, g2) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
           (fun x hk => let '(r0, g0, _) := x in GzZrC8mU.zk3 (r0, g0) hk)
           d (r, g2, e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Ex E2l Hc').
  intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
  apply (HC r g2 e' es d1 st1 ms1 Hcm EV OK Ent DR).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.
