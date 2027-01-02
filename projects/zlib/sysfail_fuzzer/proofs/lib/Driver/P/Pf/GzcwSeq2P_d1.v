(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzRunS GzRunFacts GzWriteRun
  GzRunNoWf GzCompRunNoWf GzCloseM GzCloseRunNoWf GzCloseRunQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzWriteS ZliftSeqDP GzZrC3 GzZrC5 GzKeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzcwSeqP_d1.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

 
Definition zero_res_stmt : Prop :=
  forall g gh rg gh', gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh = Prog.MRet (rg, gh') ->
    fst rg = 0 \/ fst rg = -1.
Definition comp_res_stmt : Prop :=
  forall g flush gh rg gh', gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g flush gh = Prog.MRet (rg, gh') ->
    fst rg = 0 \/ fst rg = -1.

Section Res.
  Hypothesis ZRES : zero_res_stmt.
  Hypothesis CRES : comp_res_stmt.

  Lemma cw_zero_seq_r : forall g d st (Q : Z * DS -> PState -> machine_state -> Prop) ms
      (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    List.NoDup (gz_blks g) -> incl (gz_blks g) (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 8 <= 2^32 ->
    implM PS (GzWriteS.gz_zero_z g d) st Q1 ms ->
    (forall r g1 es d1 st1 ms1,
       GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) -> (r = 0 \/ r = -1) ->
       GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
       GzKeepSeqP.gz_oldkeep d d1 ->
       Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size g1 =? 0 then 7 else 8) ->
       DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       Q1 ((r, g1), d1) st1 ms1 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => cw_k1 (cw_ret0 (r, g1)) g1 hk) d1) st1 Q ms1) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g) d) st Q ms.
  Proof.
    intros g d st Q ms Q1 WW Hsk NDO INC ND LT T0 TR Hz HC.
    destruct (GzCompRunNoWf.gz_zero_run_fine_nowf g WW Hsk (ZHooksS.gs0 d))
      as ([r g1] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & Hw).
    cbv beta in Erun. cbn [snd] in Ent.
    pose proof (ZRES g _ _ _ Erun) as RES. cbn [fst] in RES.
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
    assert (Ent8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (destruct (gz_size g1 =? 0); lia).
    pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                  (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) 8 d (gz_blks g)
                  st Q1 ms (r, g1) gh1 es Erun EL' EV Ent8 NDO INC ND LT T0 TR Hz) as Hz'.
    refine (GzZrC5.zliftS_run_eq _
              (fun hk => ZIface.sbind (gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
                           (fun rz => cw_k1 (cw_ret0 rz) (snd rz) hk)) d st Q ms _ _).
    { cbv beta. rewrite (cw_eq_skip _ g ltac:(lia)). unfold GzCloseM.gzc_zero, ZIface.sbind. rewrite Erun. reflexivity. }
    destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, EV.
    subst sch1 cfg1.
    pose proof Hw as (W1 & P1 & _). cbn [snd] in W1, P1.
    destruct (cw_k1_runL (cw_ret0 (r, g1)) g1 _ W1 P1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []))
      as (a2 & gh2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
    assert (E2l : forall l, cw_k1 (cw_ret0 (r, g1)) g1 HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                            = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
    { intros l. exact (lfr_k1 ZHooksD.G0 (cw_ret0 (r, g1)) g1 _ _ _ E2 l). }
    apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
             (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
             (fun rz hk => cw_k1 (cw_ret0 rz) (snd rz) hk)
             d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Erun E2l Hz').
    intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
    apply (HC r g1 es d1 st1 ms1 Hw RES EV OK Ent).
    - rewrite Ean. exact Etk.
    - exact Esc1.
    - exact Ecf1.
    - exact HQ1.
  Qed.

  Lemma cw_comp_seq_r : forall ret0 g1 d st (Q : Z * DS -> PState -> machine_state -> Prop) ms
      (Q1 : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop),
    GzWriteRun.gz_wokw g1 ->
    List.NoDup (gz_blks g1) -> incl (gz_blks g1) (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 8 <= 2^32 ->
    implM PS (GzWriteS.gz_comp_z g1 [] 4 d) st Q1 ms ->
    (forall r g2 ext' es d1 st1 ms1,
       GzWriteRun.wrel g1 (r, g2) (GzRunS.gz_kept (gz_blks g1) es) -> (r = 0 \/ r = -1) ->
       GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g1) [] es ->
       GzKeepSeqP.gz_oldkeep d d1 ->
       Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size g1 =? 0 then 8 else 1) ->
       DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       Q1 ((r, g2, ext'), d1) st1 ms1 ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                   (fun hk => cw_k2 (if r =? -1 then gz_err g2 else ret0) g2 hk) d1) st1 Q ms1) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => cw_k1 ret0 g1 hk) d) st Q ms.
  Proof.
    intros ret0 g1 d st Q ms Q1 WW NDO INC ND LT T0 TR Hc HC.
    destruct (GzCompRunNoWf.gz_comp_run_L_nowf g1 4 WW ltac:(lia) (ZHooksS.gs0 d))
      as ([r g2] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & Hw).
    cbv beta in Erun.
    pose proof (CRES g1 4 _ _ _ Erun) as RES. cbn [fst] in RES.
    assert (EntB : Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size g1 =? 0 then 8 else 1)).
    { destruct (Z.eqb_spec (gz_size g1) 0) as [Z1|Z1]; [exact Ent|].
      destruct (GzCompRunNoWf.gz_comp_run_bufs_nowf g1 4 WW ltac:(lia) Z1 (ZHooksS.gs0 d))
        as (a' & gh1' & es' & Erun' & EL1 & _ & _ & _ & _ & Ent' & _).
      cbv beta in Erun'. rewrite Erun in Erun'. injection Erun' as Ea Egh. subst gh1'.
      rewrite EL in EL1. apply app_inv_tail in EL1. apply (f_equal (@rev _)) in EL1. rewrite !rev_involutive in EL1.
      subst es'. exact Ent'. }
    assert (Ent8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (destruct (gz_size g1 =? 0); lia).
    unfold gz_comp_m in Erun. apply GzZrC3.sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
    destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply GzZrC3.sret_mret in Eret. destruct Eret as [Erg Egh].
    injection Erg as -> ->. subst ghx.
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
    pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                  (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] 4) 8 d (gz_blks g1)
                  st Q1 ms (r', g2', e') gh1 es Ex EL' EV Ent8 NDO INC ND LT T0 TR Hc) as Hc'.
    refine (GzZrC5.zliftS_run_eq _
              (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] 4)
                           (fun x => let '(r0, g0, _) := x in cw_k2 (if r0 =? -1 then gz_err g0 else ret0) g0 hk))
              d st Q ms _ _).
    { cbv beta. unfold cw_k1, GzCloseM.gzc_comp, gz_comp_m, ZIface.sbind. rewrite Ex. reflexivity. }
    destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, EV.
    subst sch1 cfg1.
    pose proof Hw as (W2 & P2 & _). cbn [snd] in W2, P2.
    destruct (GzCloseRunQ.gzc_wfrees_run_q GzCloseRunNoWf.def_end_free g2' (fun rr => if rr =? -1 then -1 else
                (if r' =? -1 then gz_err g2' else ret0)) (fun _ => True) _ (fun _ => I) W2 P2
                (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []))
      as (a2 & gh2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
    assert (E2l : forall l, cw_k2 (if r' =? -1 then gz_err g2' else ret0) g2' HK
                              (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                            = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
    { intros l. exact (lfr_k2 ZHooksD.G0 (if r' =? -1 then gz_err g2' else ret0) g2' _ _ _ E2 l). }
    apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
             (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] 4)
             (fun x hk => let '(r0, g0, _) := x in cw_k2 (if r0 =? -1 then gz_err g0 else ret0) g0 hk)
             d (r', g2', e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Ex E2l Hc').
    intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
    apply (HC r' g2' e' es d1 st1 ms1 Hw RES EV OK EntB).
    - rewrite Ean. exact Etk.
    - exact Esc1.
    - exact Ecf1.
    - exact HQ1.
  Qed.
End Res.
