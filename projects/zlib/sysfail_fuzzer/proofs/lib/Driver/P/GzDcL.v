(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzErrorS StrError LibBlkMap GzPathS
  GzRunFacts GzErrorRun GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzKeepSeqP GzZrC5d.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzZrC0 GzZrC5 AddrPS ZliftSeqDP GzDcW GzDcL0
  GzOpenS GzStateP GzRepsC SchedRepS RMalloc_iface RMallocTree RMallocRep ArmStmtS GzStrKeptRoP TrampSysStmt
  GzDcC GzDcI GzDcR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres ZiStmtDP ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation IR := ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DLoop.
  Context {rc : runConstT}.
  Variable tgt : GzReadM.gz_target.
  Variable p : Z.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  Variables (spk gp tp s10 s11 : word).
  Variable f : nat.
   
  Variable Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop.
   
  Variable INVX : mem -> PState -> DS -> list block -> bv 32 -> gzst -> Z -> list Z -> Prop.
   
  Variable LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop.

   
  Definition dprog (had ret : Z) (acc : list Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
    fun hk => ZIface.sbind (GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) hk f had ret acc g)
                (fun r => GzDcL0.dtail tgt r).

   
  Definition head_ms (had ret : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (fc : bv 32) (m : mem) (pc : Z) : machine_state :=
    MS (mkR ra spk gp tp t0 t1 t2 (wz p) (wz ret) a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1))
            (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
       F (wz (AddrPS.f_gz_decomp + pc)) fc None m (seg_rom PS).

  Hypothesis HLOOP : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> LOOPOK g d had ret acc ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprog had ret acc g) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 88).

  Hypothesis KEXIT : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_s32 ret ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail tgt (ret, acc, g)) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 312).

   
  Lemma L_disp_other : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
    GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
    (GzDcL0.drc ri = 0 \/ GzDcL0.drc ri = 1 \/ GzDcL0.drc ri = -1 \/ GzDcL0.drc ri = -5 \/ GzDcL0.drc ri = -6) ->
    0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) < 2^31 ->
    (had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri))
         (wz (had - Z.of_nat (length (GzDcL0.dacc acc ri)))) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV N1 N2 N3 N4 RC RM OK.
    set (r := GzDcL0.drc ri) in *. set (ao := had - Z.of_nat (length (GzDcL0.dacc acc ri))) in *.
    destruct (orb (ao =? 0) (r =? ZIface.Z_STREAM_END)) eqn:EX.
    -  
      apply (GzZrC5.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (r, GzDcL0.dacc acc ri, GzDcL0.dg2 acc g1 ri))).
      { cbv beta. rewrite (GzDcL0.dafter_other _ f had acc g1 ri N1 N2 N3 N4). fold r ao. rewrite EX. reflexivity. }
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_disp_exit ra spk gp tp t0 t1 t2 (wz r) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                               (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p r ao).
      + exact RC.
      + exact RM.
      + apply orb_true_iff in EX. destruct EX as [E|E]; [left; apply Z.eqb_eq; exact E| right; apply Z.eqb_eq in E; exact E].
      + exact (KEXIT had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc ra t0 t1 t2 (wz r) (wz ao)
                 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV ltac:(unfold gz_s32; lia)).
    -  
      apply (GzZrC5.zliftS_run_eq _ (dprog had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri))).
      { cbv beta. unfold dprog. rewrite (GzDcL0.dafter_other _ f had acc g1 ri N1 N2 N3 N4). fold r ao. rewrite EX.
        reflexivity. }
      apply orb_false_iff in EX. destruct EX as [E1 E2]. apply Z.eqb_neq in E1. apply Z.eqb_neq in E2.
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_disp_loop ra spk gp tp t0 t1 t2 (wz r) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                               (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p r ao).
      + destruct RC as [H|[H|[H|[H|H]]]]; [left; exact H| exfalso; apply E2; exact H| right; left; exact H
                                          | right; right; left; exact H| right; right; right; exact H].
      + lia.
      + exact (HLOOP had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc ra t0 t1 t2 (wz r) (wz ao)
                 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV (OK E1 E2)).
  Qed.

   
  Variables (LB : list block) (lo B GZERROR_STACK_S : Z).
  Hypothesis GZERR :
    @GzOpenS.gz_error_spec_s_stmtD rc PS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok (fun _ _ => True)
      RMallocRep.RATP ArmStmtS.prelro_cells0 RMalloc_iface.rclient_addr AddrPS.f_gz_error LibBlkMap.bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GZERROR_STACK_S.
   
  Hypothesis HX_err : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    GzZrC0.ZCPRE GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 312)) spk tp fc lo B
    /\ GzPathS.gz_path_ok g
    /\ GzStateP.gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (LibBlkMap.bmap (DState.d_blocks d) LBL) p g
    /\ GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
    /\ (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg)
     
    /\ List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  

  Hypothesis HX_post_err : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (err : Z) (msg : option (list Z)) (g3 : gzst) (d3 : DS) (st3 : PState)
      (m3 : mem) (LBL3 : list block) (fc3 : bv 32),
    INVX m st d LBL fc g had acc ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg) (gz_blks g)
      (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
    (exists alloc, g3 = gz_error_m g err msg alloc) ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      spk tp LB LBL (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) lo m st3 d3 m3 LBL3 fc3 B ->
    GzCallP.gz_bkeep d d3 LBL (GzOpenS.gz_error_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep LibBlkMap.bmap d d3 LBL LBL3 ->
    GzStateP.gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 (LibBlkMap.bmap (DState.d_blocks d3) LBL3) p g3 ->
    GzStateP.gz_in_heap (LibBlkMap.bmap (DState.d_blocks d3) LBL3) g3 LBL3 ->
    

    GzKeepSeqP.gz_oldkeep d d3 ->
    (forall b, In b (gz_blks g3) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d3 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3)) ->
    INVX m3 st3 d3 LBL3 fc3 g3 had acc.

   
  Lemma L_err : forall (had ret : Z) (acc : list Z) (g : gzst) (err : Z) (msg : option (list Z)) (m : mem)
      (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word),
    INVX m st d LBL fc g had acc ->
    bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzCallP.cstr_at PS (fun _ _ => True) m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack PS m (bv_unsigned a2) s slack
                     /\ GzStrKeptRoP.gz_str_kept_ro PS AddrPS.d_fabsent SchedRepS.sched_fpS RMalloc_iface.rclient_addr
                          (LB ++ LBL) spk tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    (forall s, msg = Some s -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    gz_s32 ret ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g3 => GzDcL0.dtail tgt (ret, acc, g3))) d)
      st (Q had)
      (MS (mkR (wz (AddrPS.f_gz_decomp + 312)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
               (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
          F (wz AddrPS.f_gz_error) fc None m (seg_rom PS)).
  Proof.
    intros had ret acc g err msg m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV Ha1 Herr HM RQ TK EIN ERT.
    destruct (HX_err had acc g m st d LBL fc INV TK)
      as (PRE & PATH & REP & HEAP & SW & MEMN & NDO & INC & ND & LT & T0).
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) MEMN (Permutation_refl _) RQ) as RUNL.
    destruct (RUNL (ZHooksS.gs0 d) SW)
      as (g3 & gh1 & es & E1 & EL & ES & EC & EV & ETK & ENT & _ & _ & SW1 & (PERM & ALLOC)).
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite app_nil_r in EL; exact EL).
    destruct gh1 as [t1' sch1 cfg1 sy1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in ES, EC, ETK, SW1, EV.
    subst sch1 cfg1.
    destruct (GzDcL0.dtail_pure tgt (ret, acc, g3)) as (a2' & EP).
    pose proof (GZERR (wz (AddrPS.f_gz_decomp + 312)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
                  (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6
                  F fc m st d LB LBL p g err msg lo B
                  ltac:(apply unsigned_lit; lia) Ha1 Herr HM PATH REP HEAP PRE) as HC0.
    pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err msg) 1 d (gz_blks g) st _ _ g3 _ es E1 EL' EV ENT
                  NDO INC ND LT T0 ltac:(unfold GzOpenS.GZERROR_TICKS in TK; lia) HC0) as HC.
    eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) (fun g3 hk => GzDcL0.dtail tgt (ret, acc, g3))
              d g3 t1' sy1 e1 l1 a2' t1' sy1 e1 [] st _ (Q had) _ E1).
    - intros l. cbn beta. rewrite EP. reflexivity.
    - exact HC.
    - intros d1 st1 ms1 [HQ1 OK] Ean Esc Ecf Edt _.
      destruct HQ1 as (F' & fc' & _ & (HP & _)).
      destruct HP as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & LBL3
                      & Ems & CP & BK & LK & REP3 & HEAP3).
      assert (BREL : forall b, In b (gz_blks g3) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. apply (Permutation_in _ PERM) in Hb.
        exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b T0
                 ltac:(unfold GzOpenS.GZERROR_TICKS in TK; lia) EV Hb). }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS).
      { assert (ET : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
        { rewrite Ean, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [exact T0|].
          unfold GzOpenS.GZERROR_TICKS in TK. lia. }
        unfold GzOpenS.GZERROR_TICKS in *. lia. }
      assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite Edt; exact SW1).
      pose proof (HX_post_err had acc g m st d LBL fc err msg g3 d1 st1 m3 LBL3 fc' INV EIN RUNL ALLOC CP BK LK REP3 HEAP3
                    OK BREL Esc Ecf AM SW3)
        as INV3.
      subst ms1.
      replace (ret_pc (wz (AddrPS.f_gz_decomp + 312))) with (wz (AddrPS.f_gz_decomp + 312))
        by (symmetry; apply ret_pc_even; [lia | reflexivity]).
      exact (KEXIT had ret acc g3 m3 st1 d1 LBL3 fc' (wz (AddrPS.f_gz_decomp + 312)) u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5
               ua6 ua7 u3 u4 u5 u6 F' INV3 ERT).
  Qed.

   
  Lemma err_then_ret_run : forall (g : gzst) (err : Z) (msg : option (list Z)) (r : Z) (acc : list Z) (gh : ZHooksS.zgS)
      (g3 : gzst) (gh1 : ZHooksS.zgS),
    GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg gh = Prog.MRet (g3, gh1) ->
    ZIface.sbind (ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg)
                    (fun g3 => ZIface.sret (r, acc, g3))) (fun r0 => GzDcL0.dtail tgt r0) gh
    = ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg)
        (fun g3 => GzDcL0.dtail tgt (r, acc, g3)) gh.
  Proof. intros g err msg r acc gh g3 gh1 E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

   
  Lemma L_disp_corrupt : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_STREAM_ERROR \/ GzDcL0.drc ri = ZIface.Z_NEED_DICT ->
    (let a := AddrPS.a_gz_decomp_1 in let s := GzReadM.msg_inflate_corrupt in
     GzCallP.cstr_at PS (fun _ _ => True) m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
     /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
          /\ GzStrKeptRoP.gz_str_kept_ro PS AddrPS.d_fabsent SchedRepS.sched_fpS RMalloc_iface.rclient_addr
               (LB ++ LBL) spk tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
          /\ GzOpenS.msg_avoids_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p (GzDcL0.dg2 acc g1 ri) a
               (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
          /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
    (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size (GzDcL0.dg2 acc g1 ri) GzReadM.msg_inflate_corrupt))) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC HM RQ TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *. set (r := GzDcL0.drc ri) in *.
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & _ & SW & MEMN & _).
    destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) (gz_blks g2)
                MEMN (Permutation_refl _) (fun s E => match E with eq_refl => RQ end) (ZHooksS.gs0 d) SW)
      as (g3 & gh1 & es & E1 & _).
    apply (GzZrC5.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt))
                          (fun g3 => GzDcL0.dtail tgt (r, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_corrupt _ f had acc g1 ri RC). fold g2 r. exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. apply (GzDcW.decomp_disp_corrupt ra spk gp tp t0 t1 t2 (wz r) (wz ao) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                             (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p r).
    - destruct RC as [H|H]; [right; exact H| left; exact H].
    - exact (L_err had r (GzDcL0.dacc acc ri) g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) m st d LBL fc
               t0 t1 t2 (wz (-2)) (wz AddrPS.a_gz_decomp_1) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
               ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy)
               ltac:(rewrite unsigned_lit by lia; exact HM)
               (fun s E => match E with eq_refl => RQ end) TK ltac:(right; right; right; left; reflexivity)
               ltac:(destruct RC as [H|H]; rewrite H; unfold gz_s32; split; vm_compute; easy)).
  Qed.

  Lemma L_disp_oom : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_MEM_ERROR ->
    (let a := AddrPS.a_gz_decomp_2 in let s := GzReadM.msg_oom in
     GzCallP.cstr_at PS (fun _ _ => True) m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
     /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
          /\ GzStrKeptRoP.gz_str_kept_ro PS AddrPS.d_fabsent SchedRepS.sched_fpS RMalloc_iface.rclient_addr
               (LB ++ LBL) spk tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
          /\ GzOpenS.msg_avoids_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p (GzDcL0.dg2 acc g1 ri) a
               (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
          /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
    (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size (GzDcL0.dg2 acc g1 ri) GzReadM.msg_oom))) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC HM RQ TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & _ & SW & MEMN & _).
    destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) (gz_blks g2)
                MEMN (Permutation_refl _) (fun s E => match E with eq_refl => RQ end) (ZHooksS.gs0 d) SW)
      as (g3 & gh1 & es & E1 & _).
    apply (GzZrC5.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                          (fun g3 => GzDcL0.dtail tgt (ZIface.Z_MEM_ERROR, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_oom _ f had acc g1 ri RC). fold g2. rewrite RC.
      exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    rewrite RC.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. apply (GzDcW.decomp_disp_oom ra spk gp tp t0 t1 t2 (wz (-4)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                             (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p).
    exact (L_err had (-4) (GzDcL0.dacc acc ri) g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) m st d LBL fc
             t0 t1 t2 (wz (-4)) (wz AddrPS.a_gz_decomp_2) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
             ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy)
             ltac:(rewrite unsigned_lit by lia; exact HM)
             (fun s E => match E with eq_refl => RQ end) TK ltac:(do 5 right; left; reflexivity)
             ltac:(unfold gz_s32; split; vm_compute; easy)).
  Qed.

   
   
  Hypothesis HX_cells : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    (exists (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
       rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
       /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
       /\ ao = had - Z.of_nat (length acc))
    /\ GzStateP.gz_has_def g = false /\ GzStateP.gz_rd g = true /\ mem_inv PS m.
  

  Hypothesis HX_junkw : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    exists (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ (forall m' : mem,
            munch [(p + 72, p + 148)] m m' -> wmono PS m m' -> mem_inv PS m' ->
            rw_cells PS m' p (GzStateP.gz_cells (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) pa ma ia oa nx st0
                                jk hw ef rs fn (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g))
                                no ao pad1 pad2 zr1 zr2) ->
            INVX m' st d LBL fc (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) had acc).

   
  Lemma L_disp_junk : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_DATA_ERROR -> gz_junk (GzDcL0.dg2 acc g1 ri) = 1 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC J.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    set (g' := gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))).
    apply (GzZrC5.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (ZIface.Z_OK, GzDcL0.dacc acc ri, g'))).
    { cbv beta. rewrite (GzDcL0.dafter_junk _ f had acc g1 ri RC J). reflexivity. }
    destruct (HX_cells had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV) as (_ & HD & HR & MI).
    destruct (HX_junkw had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV)
      as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao' & pad1 & pad2 & zr1 & zr2 &
          Hc & L1 & L2 & L3 & L4 & HST).
    rewrite RC. refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. apply (GzDcW.decomp_disp_junk ra spk gp tp t0 t1 t2 (wz (-3)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                             (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p g2 pa ma ia oa nx st0 jk hw ef rs fn ni
                             no ao' pad1 pad2 zr1 zr2).
    - lia.
    - lia.
    - exact HD.
    - exact HR.
    - exact J.
    - exact Hc.
    - exact L1.
    - exact L2.
    - exact L3.
    - exact L4.
    - exact MI.
    - intros m' MU WM MI' Hc'.
      pose proof (HST m' MU WM MI' Hc') as INV'.
      exact (KEXIT had ZIface.Z_OK (GzDcL0.dacc acc ri) g' m' st d LBL fc ra t0 t1 t2 (wz 1) (wz 1) a2 a3 a4 a5 a6 a7
               t3 t4 t5 t6 F INV' ltac:(unfold gz_s32; split; vm_compute; easy)).
  Qed.

  

  Lemma L_disp_data : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao mw : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_DATA_ERROR -> gz_junk (GzDcL0.dg2 acc g1 ri) <> 1 ->
    -2^31 <= gz_junk (GzDcL0.dg2 acc g1 ri) < 2^31 ->
    rw_cells PS m (p + 184) [C8 (wz mw)] -> 0 <= mw < 2^64 ->
    (mw =? 0) = (ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))) =? ZIface.MSG_NULL) ->
    (let a := if mw =? 0 then AddrPS.a_gz_decomp_3 else mw in
     let s := if ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))) =? ZIface.MSG_NULL then GzReadM.msg_data_error
              else ZApiMisc.zmsg (ZIface.zs_msg (ZIface.zr_strm (snd (fst ri)))) in
     (GzCallP.cstr_at PS (fun _ _ => True) m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
      /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
           /\ GzStrKeptRoP.gz_str_kept_ro PS AddrPS.d_fabsent SchedRepS.sched_fpS RMalloc_iface.rclient_addr
                (LB ++ LBL) spk tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ GzOpenS.msg_avoids_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p (GzDcL0.dg2 acc g1 ri) a
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47)
     /\ (forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size (GzDcL0.dg2 acc g1 ri) s)))) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao mw INV RC J JR HMW MWR EMW HMS TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    set (zm := ZIface.zs_msg (ZIface.zr_strm (snd (fst ri)))) in *.
    set (s := if zm =? ZIface.MSG_NULL then GzReadM.msg_data_error else ZApiMisc.zmsg zm) in *.
    cbv zeta in HMS. destruct HMS as (HM & RQ).
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & _ & SW & MEMN & _).
    destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g2 ZIface.Z_DATA_ERROR (Some s) (gz_blks g2)
                MEMN (Permutation_refl _) (fun s' E => match E with eq_refl => RQ end) (ZHooksS.gs0 d) SW)
      as (g3 & gh1 & es & E1 & _).
    apply (GzZrC5.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_DATA_ERROR (Some s))
                          (fun g3 => GzDcL0.dtail tgt (ZIface.Z_DATA_ERROR, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_data _ f had acc g1 ri RC J). fold g2 zm s. rewrite RC.
      exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    destruct (HX_cells had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV)
      as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao' & pad1 & pad2 & zr1 & zr2 &
           Hc & L1 & L2 & L3 & L4 & _) & HD & HR & MI).
    rewrite RC. refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. apply (GzDcW.decomp_disp_data ra spk gp tp t0 t1 t2 (wz (-3)) (wz ao) a2 a3 a4 a5 a6 a7 (wz (p + 136))
                             (sx32 (wz had)) (wz (-1)) s10 s11 t3 t4 t5 t6 F fc m p g2 pa ma ia oa nx st0 jk hw ef rs fn ni
                             no ao' pad1 pad2 zr1 zr2); try lia; try assumption.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    apply (GzDcW.decomp_data_msg ra spk gp tp t0 t1 t2 (wz (-3)) (wz 1) (wz (gz_junk g2)) a2 a3 a4 a5 a6 a7 (wz (p + 136))
             (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 F fc m p mw);
      try lia; [exact HMW|].
    exact (L_err had (-3) (GzDcL0.dacc acc ri) g2 ZIface.Z_DATA_ERROR (Some s) m st d LBL fc
             t0 t1 t2 (wz (-3)) (wz (if mw =? 0 then AddrPS.a_gz_decomp_3 else mw)) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
             ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy)
             ltac:(rewrite unsigned_lit by (destruct (mw =? 0); lia); exact HM)
             (fun s' E => match E with eq_refl => RQ end) TK ltac:(do 4 right; left; reflexivity)
             ltac:(unfold gz_s32; split; vm_compute; easy)).
  Qed.

   
   
  Definition msg_clause (m : mem) (LBL : list block) (d : DS) (g : gzst) (a : Z) (s : list Z) : Prop :=
    GzCallP.cstr_at PS (fun _ _ => True) m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack PS m a s slack
         /\ GzStrKeptRoP.gz_str_kept_ro PS AddrPS.d_fabsent SchedRepS.sched_fpS RMalloc_iface.rclient_addr
              (LB ++ LBL) spk tp a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a
              (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47.

   
  Hypothesis HX_lit : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    msg_clause m LBL d g AddrPS.a_gz_decomp_1 GzReadM.msg_inflate_corrupt
    /\ msg_clause m LBL d g AddrPS.a_gz_decomp_2 GzReadM.msg_oom
    /\ msg_clause m LBL d g AddrPS.a_gz_decomp_3 GzReadM.msg_data_error.
  Hypothesis HX_mw : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state),
    INVX m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    exists mw, rw_cells PS m (p + 184) [C8 (wz mw)] /\ 0 <= mw < 2^64
      /\ (mw =? 0) = (ZIface.zs_msg z =? ZIface.MSG_NULL)
      /\ (mw <> 0 -> msg_clause m LBL d g mw (ZApiMisc.zmsg (ZIface.zs_msg z))).
  Hypothesis HX_req : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    forall s, Z.of_nat (length s) <= 40 -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
  Hypothesis HX_junkr : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> -2^31 <= gz_junk g < 2^31.

  Lemma L_disp : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    In (GzDcL0.drc ri) [0; 1; 2; -2; -3; -4; -5] ->
    0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) < 2^31 ->
    (GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
     GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
     had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri))
         (wz (had - Z.of_nat (length (GzDcL0.dacc acc ri)))) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 144).
  Proof.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RCS RM OK TK.
    destruct (HX_lit had (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc INV) as (C1 & C2 & C3).
    pose proof (HX_req had (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc INV) as RQ.
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_STREAM_ERROR) as [E|N1];
      [eapply L_disp_corrupt; [exact INV| left; exact E| exact C1| apply RQ; cbv; discriminate| exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_NEED_DICT) as [E|N2];
      [eapply L_disp_corrupt; [exact INV| right; exact E| exact C1| apply RQ; cbv; discriminate| exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_MEM_ERROR) as [E|N3];
      [eapply L_disp_oom; [exact INV| exact E| exact C2| apply RQ; cbv; discriminate| exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_DATA_ERROR) as [E|N4].
    - destruct (Z.eq_dec (gz_junk (GzDcL0.dg2 acc g1 ri)) 1) as [J|J]; [eapply L_disp_junk; eassumption|].
      destruct (HX_mw had (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc _ _ INV (GzDcL0.dg2_strm acc g1 ri))
        as (mw & HMW & MWR & EMW & CL).
      apply (L_disp_data had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F _ mw INV E J
               (HX_junkr _ _ _ _ _ _ _ _ INV) HMW MWR EMW); [| exact TK].
      cbv zeta. destruct (mw =? 0) eqn:M0.
      + rewrite <- EMW. split; [exact C3| apply RQ; cbv; discriminate].
      + rewrite <- EMW. apply Z.eqb_neq in M0. split; [exact (CL M0)|].
        apply RQ. destruct CL as (_ & _ & L40 & _); [exact M0| exact L40].
    - apply (L_disp_other had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV N1 N2 N3 N4);
        [| exact RM | exact (OK N1 N2 N3 N4)].
      cbn [In] in RCS. unfold ZIface.Z_STREAM_ERROR, ZIface.Z_NEED_DICT, ZIface.Z_MEM_ERROR, ZIface.Z_DATA_ERROR in *.
      lia.
  Qed.

   
  Hypothesis HX_junk0 : forall (had : Z) (acc : list Z) (g : gzst) (m m' : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    INVX m st d LBL fc g had acc ->
    rw_cells PS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    munch [(p + 68, p + 72)] m m' -> wmono PS m m' -> mem_inv PS m' ->
    rw_cells PS m' p (GzStateP.gz_cells (gz_set_junk 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    INVX m' st d LBL fc (gz_set_junk 0 g) had acc.

  Lemma L_after_infl : forall (had ret : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2c g1 ri) had (GzDcL0.dacc acc ri) ->
    In (GzDcL0.drc ri) [0; 1; 2; -2; -3; -4; -5] ->
    0 <= had < 2^31 -> 0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) ->
    (GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
     GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
     had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had ret (wz (AddrPS.f_gz_decomp + 128)) t0 t1 t2 (wz (GzDcL0.drc ri)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         F fc m 128).
  Proof.
    intros had ret acc g1 ri m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RCS HH HR0 OK TK.
    destruct (HX_cells had (GzDcL0.dacc acc ri) (GzDcL0.dg2c g1 ri) m st d LBL fc INV)
      as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
           Hc & L1 & L2 & L3 & L4 & Eao) & HD & HRD & MI).
    assert (S3 : sx32 (wz had) = wz had) by (apply sx32_small; lia).
    destruct (0 <? Z.of_nat (length (GzDcL0.dacc acc ri))) eqn:E0.
    -  
      apply Z.ltb_lt in E0.
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_after_inflate_out (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz ret)
                               (wz (GzDcL0.drc ri)) a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz (-1)) (wz (-3)) (wz (-4))
                               (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 F fc m p (GzDcL0.dg2c g1 ri)
                               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 had); try lia; try assumption.
      intros m' MU WM MI' Hc'.
      pose proof (HX_junk0 had (GzDcL0.dacc acc ri) (GzDcL0.dg2c g1 ri) m m' st d LBL fc pa ma ia oa nx st0 jk hw ef rs fn
                    ni no ao pad1 pad2 zr1 zr2 INV Hc MU WM MI' Hc') as INV'.
      assert (EG : gz_set_junk 0 (GzDcL0.dg2c g1 ri) = GzDcL0.dg2 acc g1 ri)
        by (rewrite GzDcL0.dg2_eq, (proj2 (Z.ltb_lt _ _) E0); reflexivity).
      rewrite EG in INV'. rewrite <- S3. subst ao.
      exact (L_disp had acc g1 ri m' st d LBL fc (wz (AddrPS.f_gz_decomp + 128)) t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
               INV' RCS ltac:(lia) OK TK).
    -  
      apply Z.ltb_ge in E0.
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_after_inflate_none (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz ret)
                               (wz (GzDcL0.drc ri)) a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz (-1)) (wz (-3)) (wz (-4))
                               (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6 F fc m p (GzDcL0.dg2c g1 ri)
                               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 had); try lia; try assumption.
      assert (EG : GzDcL0.dg2c g1 ri = GzDcL0.dg2 acc g1 ri)
        by (rewrite GzDcL0.dg2_eq, (proj2 (Z.ltb_ge _ _) E0); reflexivity).
      rewrite EG in INV. rewrite <- S3. subst ao.
      exact (L_disp had acc g1 ri m st d LBL fc (wz (AddrPS.f_gz_decomp + 128)) t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F
               INV RCS ltac:(lia) OK TK).
  Qed.

   
   
  Definition XI (L : N -> option block) (HA : Z -> option Z) (ist : InflateState.inflate_state) (outp cap : Z)
      (a : Z) : Prop :=
    exists i zr h, GzDcR.infl_X L HA (p + 136) ist outp cap i zr h a.

   
  Hypothesis HX_infl : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS < 2^31 ->
    exists (HA : Z -> option Z) (inp outp : Z),
      GzZrC0.ZCPRE ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS m st d LB LBL (wz (AddrPS.f_gz_decomp + 128)) spk tp fc lo B
      /\ implM PS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkP.hi_req ZiStmtHkP.HI_ZC) ZHooksD.G0
                     (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist
                                  (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                  ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
           (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
              ZiStmtZcE.zi_hook_postE
                (GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                   ist' zr hd') d st LB LBL m
                (wz (AddrPS.f_gz_decomp + 128)) spk gp tp (wz p) (wz ret) (wz (p + 136)) (sx32 (wz had)) (wz (-1))
                (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 lo B (ZIface.zr_rc zr) d' st'
                (GzDcR.infl_P HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist ist' zr hd')
                ms')
           (MS (mkR (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136))
                    (wz ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4))
                    (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
               F (wz ZiStmt2DP.P_INFLATE) fc None m (seg_rom PS))
      /\ (forall i zr h x, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= x < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
            ~ GzDcR.infl_X (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                i zr h x)
      /\ (forall ri d1 st1 m' fc' nb NL,
            GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
              GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
              spk tp LB LBL (XI (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist outp (had - Z.of_nat (length acc)))
              lo m st1 d1 m' (NL ++ LBL) fc' B ->
            GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d1 LBL (NL ++ LBL) ->
            DState.d_blocks d1 = nb ++ DState.d_blocks d ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS ->
            (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
            List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
             
            GzReadRunPf.dinv (GzDcL0.dg2c g ri) ->
            GzDcR.infl_P HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist
              (fst (fst ri)) (snd (fst ri)) (snd ri) m' (LibBlkMap.bmap (DState.d_blocks d1) (NL ++ LBL)) nb [] ->
             
            0 <= ZIface.zr_consumed (snd (fst ri)) ->
            INVX m' st1 d1 (NL ++ LBL) fc' (GzDcL0.dg2c g ri) had (GzDcL0.dacc acc ri)).

  Hypothesis INFLRUN : GzDcC.INFLRUN_stmt.

  Lemma L_infl : forall (had ret : Z) (acc : list Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
      (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
    INVX m st d LBL fc g1 had acc -> gz_strm g1 = GzInf z ist -> 0 < gz_avail_in g1 -> Z.of_nat (length acc) < had ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
      (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
      (ZHooksS.gs0 d) = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
    (forall l, ZIface.sbind (GzDcL0.dafter (ZHooksS.hooksS ZHooksD.G0) f had acc g1 a) (fun r => GzDcL0.dtail tgt r)
                 (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
               = Prog.MRet (a2', ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
    GzReadRunPf.dinv (GzDcL0.dg2c g1 a) -> 0 <= ZIface.zr_consumed (snd (fst a)) ->
    In (GzDcL0.drc a) [0; 1; 2; -2; -3; -4; -5] ->
    0 <= had < 2^31 -> 0 <= had - Z.of_nat (length (GzDcL0.dacc acc a)) ->
    (forall d1, DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
       GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
       GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR ->
       had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 -> GzDcL0.drc a <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.drc a) (GzDcL0.dacc acc a)) ->
    DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS < 2^31 -> tk + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                           (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                                           ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                        (fun ri => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri)
                                                     (fun r => GzDcL0.dtail tgt r))) d) st (Q had)
      (MS (mkR (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2))
               s10 s11 t3 t4 t5 t6)
          F (wz ZiStmt2DP.P_INFLATE) fc None m (seg_rom PS)).
  Proof.
    intros had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1 a2' tk2 sy2 e2 l2
      INV HS HA0 HLT RUN KRUN DV KZ RCS HH HR0 OK TKI TKE.
    destruct (HX_infl had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HA0 HLT TKI)
      as (HA & inp & outp & PRE & HC & HSYS & HPOST).
    set (L := LibBlkMap.bmap (DState.d_blocks d) LBL) in *.
    set (cap := had - Z.of_nat (length acc)) in *.
    eapply (GzDcI.infl_step INFLRUN ZiStmtDP.ZI_STACK_P ZiStmt2DP.ZI2_TICKS (XI L HA ist outp cap) d st LB LBL m
              (wz (AddrPS.f_gz_decomp + 128)) spk gp tp (wz p) (wz ret) (wz (p + 136)) (sx32 (wz had)) (wz (-1))
              (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 fc lo B
              (GzDcR.infl_X L HA (p + 136) ist outp cap)
              (GzDcR.infl_P HA (p + 136) inp (GzReadM.gz_in_bytes g1) outp cap ist)
              ist (GzReadM.gz_in_bytes g1) cap z _
              (fun ri hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r))
              (Q had) _ a tk sy1 e1 l1 a2' tk2 sy2 e2 l2 PRE).
    - intros i zr h x Hx. exists i, zr, h. exact Hx.
    - exact HSYS.
    - intros i zr h m' L' nb fr (E & _). exact E.
    - exact HC.
    - exact RUN.
    - exact KRUN.
    - intros d1 st1 ms1 HG Ean Esc Ecf Edt _.
      destruct a as [[ist' zr] hd'].
      destruct HG as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & nb & NL
                      & Ems & CP & LK & EB & ES & EC & ESY & _ & EAL & EIDS & ND & LR & HP).
      pose proof (HPOST ((ist', zr), hd') d1 st1 m' fc' nb NL CP LK EB ES EC ESY EAL EIDS ND LR DV HP KZ) as INV1.
      subst ms1.
      replace (ret_pc (wz (AddrPS.f_gz_decomp + 128))) with (wz (AddrPS.f_gz_decomp + 128))
        by (symmetry; apply ret_pc_even; [lia | reflexivity]).
      exact (L_after_infl had ret acc g1 ((ist', zr), hd') m' st1 d1 (NL ++ LBL) fc' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7
               u3 u4 u5 u6 FR' INV1 RCS HH HR0 (OK d1 Ean Esc Ecf Edt) ltac:(rewrite Ean; exact TKE)).
  Qed.

  

  Definition IOK (had ret : Z) (acc : list Z) (g1 : gzst) (gh : ZHooksS.zgS) : Prop :=
    exists (z : ZIface.zstrm) (ist : InflateState.inflate_state) (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z)
           (l1 : list ZHooksD.zev) (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z)
           (l2 : list ZHooksD.zev),
      gz_strm g1 = GzInf z ist
      /\ InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
           (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH
           GzHeader.gz_header_zero gh
         = Prog.MRet (a, ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l1)
      /\ (forall l, ZIface.sbind (GzDcL0.dafter (ZHooksS.hooksS ZHooksD.G0) f had acc g1 a) (fun r => GzDcL0.dtail tgt r)
                      (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l)
                    = Prog.MRet (a2', ZHooksS.mkGS tk2 (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy2 e2 (l2 ++ l)))
      /\ GzReadRunPf.dinv (GzDcL0.dg2c g1 a) /\ 0 <= ZIface.zr_consumed (snd (fst a))
      /\ In (GzDcL0.drc a) [0; 1; 2; -2; -3; -4; -5]
      /\ 0 <= had < 2^31 /\ 0 <= had - Z.of_nat (length (GzDcL0.dacc acc a))
      /\ ZHooksS.gs_tick gh + ZiStmt2DP.ZI2_TICKS < 2^31 /\ tk + GzOpenS.GZERROR_TICKS < 2^31
      /\ Z.of_nat (length acc) < had
      /\ (forall d1, DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh ->
            DState.d_cfg d1 = ZHooksS.gs_cfg gh -> DslZlibS.zt_sys (DState.d_t d1) = sy1 ->
            DslZlibS.zt_errno (DState.d_t d1) = e1 ->
            GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
            GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR ->
            had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 -> GzDcL0.drc a <> 1 ->
            LOOPOK (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.drc a) (GzDcL0.dacc acc a)).

  Lemma L_infl' : forall (had ret : Z) (acc : list Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g1 had acc -> 0 < gz_avail_in g1 -> IOK had ret acc g1 (ZHooksS.gs0 d) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzDcL0.drest hk f had ret acc (0, g1)) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (MS (mkR (wz (AddrPS.f_gz_decomp + 128)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2))
               s10 s11 t3 t4 t5 t6)
          F (wz ZiStmt2DP.P_INFLATE) fc None m (seg_rom PS)).
  Proof.
    intros had ret acc g1 m st d LBL fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0
      (z & ist & a & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & HS & RUN & KRUN & DV & KZ & RCS & HH & HR0 & TKI & TKE
       & HLT & OK).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick] in TKI.
    cbn [ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg] in RUN, KRUN, OK.
     
    apply (GzZrC5.zliftS_run_eq _
             (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                        (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                                        ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                          (fun ri => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)))).
    { cbv beta. rewrite (GzDcL0.drest_infl _ f had ret acc 0 g1 z ist ltac:(lia) ltac:(lia) HS).
      unfold ZIface.sbind at 1 2 3. cbn [ZHooksS.gs0]. rewrite RUN. reflexivity. }
    apply (L_infl had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1 a2' tk2 sy2
             e2 l2 INV HS HA0 HLT RUN KRUN DV KZ RCS HH HR0); [| exact TKI | exact TKE].
    intros d1 E1 E2 E3 E4. apply OK; [exact E1| exact E2| exact E3| rewrite E4; reflexivity| rewrite E4; reflexivity].
  Qed.

   
  Hypothesis HX_avail : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_avail_in g = 0 -> DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S < 2^31 ->
    exists QA : (Z * gzst) * DS -> PState -> machine_state -> Prop,
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st QA
        (MS (mkR (wz (AddrPS.f_gz_decomp + 104)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
                 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
            F (wz AddrPS.f_gz_avail) fc None m (seg_rom PS))
      /\ (forall rc g1 d1 st1 ms1, QA ((rc, g1), d1) st1 ms1 ->
             
            GzKeepSeqP.gz_oldkeep d d1 ->
            (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S ->
            SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
            exists (m' : mem) (LBL' : list block) (fc' : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
                   (F' : bvmap 5 word),
              ms1 = MS (mkR (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz p) (wz ret) (wz rc) ua1 ua2 ua3 ua4
                            ua5 ua6 ua7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2)
                            (wz (-2)) s10 s11 u3 u4 u5 u6)
                       F' (wz (AddrPS.f_gz_decomp + 104)) fc' None m' (seg_rom PS)
              /\ INVX m' st1 d1 LBL' fc' g1 had acc).
   
  Hypothesis HX_tab : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  Hypothesis HX_lit4 : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> msg_clause m LBL d g AddrPS.a_gz_decomp_4 GzReadM.msg_unexpected_eof.
  Hypothesis HX_errw : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> sx32 (wz (gz_err g)) = wz (gz_err g).
   
  Hypothesis HX_errr : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> gz_s32 (gz_err g).

   
  Definition AOK (had ret : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS) : Prop :=
    exists (rc : Z) (g1 : gzst) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
           (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
      GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g gh
        = Prog.MRet ((rc, g1), ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l1)
      /\ (forall l, ZIface.sbind (GzDcL0.drest (ZHooksS.hooksS ZHooksD.G0) f had ret acc (rc, g1))
                      (fun r => GzDcL0.dtail tgt r) (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l)
                    = Prog.MRet (a2', ZHooksS.mkGS tk2 (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy2 e2 (l2 ++ l)))
      /\ (rc = -1 \/ rc = 0)
      /\ gz_s32 ret
      /\ (rc = 0 -> gz_avail_in g1 <> 0 ->
            0 < gz_avail_in g1 < 2^31 /\ IOK had ret acc g1 (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 []))
      /\ (rc = 0 -> gz_avail_in g1 = 0 -> 0 <= gz_again g1 < 2^31)
      /\ ZHooksS.gs_tick gh + GzReadP.GZAVAIL_TICKS_S < 2^31 /\ tk + GzOpenS.GZERROR_TICKS < 2^31
       
      /\ exists es : list ZHooksD.zev,
           l1 = rev es ++ ZHooksS.gs_log gh
           /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) (gz_blks g) [] es
           /\ Z.of_nat (GzRunS.gz_ntick es) <= GzReadP.GZAVAIL_TICKS_S
           /\ Permutation (gz_blks g1) (GzRunS.gz_kept (gz_blks g) es)
           /\ tk = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
           /\ SysState.sys_wf sy1.

  Lemma L_avail : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_avail_in g = 0 -> AOK had ret acc g (ZHooksS.gs0 d) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
                             (fun ra => ZIface.sbind (GzDcL0.drest hk f had ret acc ra) (fun r => GzDcL0.dtail tgt r))) d)
      st (Q had)
      (MS (mkR (wz (AddrPS.f_gz_decomp + 104)) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
               (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6)
          F (wz AddrPS.f_gz_avail) fc None m (seg_rom PS)).
  Proof.
    intros had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0
      (rcv & g1 & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & RUN & KRUN & RC & RT & HINF & HEOF & TKA & TKE &
       es & EL & EV & ENT & PERM & ETK & SW1).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log] in TKA, EL, EV, ETK.
    rewrite app_nil_r in EL.
    destruct (HX_tab had acc g m st d LBL fc INV) as (NDO & INC & ND & LT & T0).
    cbn [ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg] in RUN, KRUN, HINF.
    destruct (HX_avail had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0 TKA)
      as (QA & HC0 & HPOST).
    assert (TAV : 0 <= GzReadP.GZAVAIL_TICKS_S) by (unfold GzReadP.GZAVAIL_TICKS_S; lia).
    pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) GzReadP.GZAVAIL_TICKS_S
                  d (gz_blks g) st QA _ (rcv, g1) _ es RUN EL EV ENT NDO INC ND LT T0 ltac:(lia) HC0) as HC.
    eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
              (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
              (fun ra hk => ZIface.sbind (GzDcL0.drest hk f had ret acc ra) (fun r => GzDcL0.dtail tgt r))
              d (rcv, g1) tk sy1 e1 l1 a2' tk2 sy2 e2 l2 st _ (Q had) _ RUN KRUN HC).
    intros d1 st1 ms1 [HQ OK] Ean Esc Ecf Edt _.
    assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb. apply (Permutation_in _ PERM) in Hb.
      exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b T0 ltac:(lia) EV Hb). }
    assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S).
    { assert (ET : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite Ean, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [exact T0| lia]. }
      lia. }
    assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite Edt; exact SW1).
    destruct (HPOST rcv g1 d1 st1 ms1 HQ OK BREL Esc Ecf AM SW3)
      as (m' & LBL' & fc' & u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & Ems & INV1).
    subst ms1.
    destruct (HX_cells had acc g1 m' st1 d1 LBL' fc' INV1)
      as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
           Hc & L1 & L2 & L3 & L4 & _) & _ & _ & MI).
    assert (G0d1 : ZHooksS.gs0 d1 = ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 [])
      by (unfold ZHooksS.gs0; rewrite Ean, Esc, Ecf, Edt; reflexivity).
    destruct RC as [-> | ->].
    -  
      apply (GzZrC5.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (gz_err g1, acc, g1))).
      { cbv beta. rewrite GzDcL0.drest_fail. reflexivity. }
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      apply (GzDcW.decomp_avail_fail (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz ret) ua1 ua2 ua3 ua4 ua5 ua6 ua7
               (wz (p + 136)) (sx32 (wz had)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 u3 u4 u5 u6 F' fc' m' p g1
               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); try lia; try assumption.
      rewrite (HX_errw had acc g1 m' st1 d1 LBL' fc' INV1).
      exact (KEXIT had (gz_err g1) acc g1 m' st1 d1 LBL' fc' (wz (AddrPS.f_gz_decomp + 104)) u0 u1 u2 (wz (-1)) ua1 ua2
               ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1 (HX_errr had acc g1 m' st1 d1 LBL' fc' INV1)).
    - destruct (Z.eq_dec (gz_avail_in g1) 0) as [E0|E0].
      +  
        pose proof (HEOF eq_refl E0) as AGR.
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (GzDcW.decomp_avail_empty (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz ret) ua1 ua2 ua3 ua4 ua5 ua6
                 ua7 (wz (p + 136)) (sx32 (wz had)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 u3 u4 u5 u6 F' fc' m'
                 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); try lia; try assumption.
        destruct (Z.eq_dec (gz_again g1) 0) as [AG|AG].
        *  
          assert (TK1 : DState.d_alloc_n d1 + GzOpenS.GZERROR_TICKS < 2^31) by (rewrite Ean; exact TKE).
          destruct (HX_err had acc g1 m' st1 d1 LBL' fc' INV1 TK1) as (_ & _ & _ & _ & SW & MEMN & _).
          pose proof (HX_req had acc g1 m' st1 d1 LBL' fc' INV1 GzReadM.msg_unexpected_eof ltac:(cbv; discriminate)) as RQ.
          destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof)
                      (gz_blks g1) MEMN (Permutation_refl _) (fun s E => match E with eq_refl => RQ end) (ZHooksS.gs0 d1) SW)
            as (g3 & gh3 & es3 & E3 & _).
          apply (GzZrC5.zliftS_run_eq _
                   (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                                (fun g3 => GzDcL0.dtail tgt (ret, acc, g3)))).
          { cbv beta. rewrite (GzDcL0.drest_eof _ f had ret acc 0 g1 ltac:(lia) E0). rewrite AG. cbn [Z.eqb].
            exact (err_then_ret_run _ _ _ _ _ _ _ _ E3). }
          refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
          apply (GzDcW.decomp_eof_error (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz ret) (sx32 (wz 0)) ua1 ua2
                   ua3 ua4 ua5 ua6 ua7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2))
                   s10 s11 u3 u4 u5 u6 F' fc' m' p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
            try lia; try assumption.
          exact (L_err had ret acc g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) m' st1 d1 LBL' fc'
                   u0 u1 u2 (wz (-5)) (wz AddrPS.a_gz_decomp_4) ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1
                   ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy)
                   ltac:(rewrite unsigned_lit by lia; exact (HX_lit4 had acc g1 m' st1 d1 LBL' fc' INV1))
                   (fun s E => match E with eq_refl => RQ end) TK1 ltac:(right; left; reflexivity) RT).
        *  
          apply (GzZrC5.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (ret, acc, g1))).
          { cbv beta. rewrite (GzDcL0.drest_eof _ f had ret acc 0 g1 ltac:(lia) E0).
            rewrite (proj2 (Z.eqb_neq _ _) AG). reflexivity. }
          refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
          apply (GzDcW.decomp_eof_again (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz ret) (sx32 (wz 0)) ua1 ua2
                   ua3 ua4 ua5 ua6 ua7 (wz (p + 136)) (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2))
                   s10 s11 u3 u4 u5 u6 F' fc' m' p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
            try lia; try assumption.
          exact (KEXIT had ret acc g1 m' st1 d1 LBL' fc' (wz (AddrPS.f_gz_decomp + 104)) u0 u1 u2 (wz (gz_again g1)) ua1 ua2
                   ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1 RT).
      +  
        destruct (HINF eq_refl E0) as (ALT & IK).
        refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (GzDcW.decomp_avail_inflate (wz (AddrPS.f_gz_decomp + 104)) spk gp tp u0 u1 u2 (wz ret) ua1 ua2 ua3 ua4 ua5 ua6
                 ua7 (sx32 (wz had)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 u3 u4 u5 u6 F' fc' m' p g1
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); try lia; try assumption.
        rewrite <- G0d1 in IK.
        exact (L_infl' had ret acc g1 m' st1 d1 LBL' fc' u0 u1 u2 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1
                 ltac:(lia) IK).
  Qed.

   
  Definition dprogS (had ret : Z) (acc : list Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
    fun hk => ZIface.sbind (GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) hk (S f) had ret acc g)
                (fun r => GzDcL0.dtail tgt r).

  Lemma L_head : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc ->
    (if gz_avail_in g =? 0 then AOK had ret acc g (ZHooksS.gs0 d)
     else 0 < gz_avail_in g < 2^31 /\ IOK had ret acc g (ZHooksS.gs0 d)) ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprogS had ret acc g) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 88).
  Proof.
    intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HM.
    destruct (HX_cells had acc g m st d LBL fc INV)
      as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
           Hc & L1 & L2 & L3 & L4 & _) & _ & _ & MI).
    destruct (gz_avail_in g =? 0) eqn:E.
    -  
      apply Z.eqb_eq in E.
      pose proof HM as (rcv & g1 & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & RUN & _).
      apply (GzZrC5.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
                            (fun ra => ZIface.sbind (GzDcL0.drest hk f had ret acc ra) (fun r => GzDcL0.dtail tgt r)))).
      { cbv beta. unfold dprogS. rewrite GzDcL0.dloop_S. rewrite (proj2 (Z.eqb_eq _ _) E).
        unfold ZIface.sbind at 1 2 3. rewrite RUN. reflexivity. }
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_head_avail ra spk gp tp t0 t1 t2 (wz ret) a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136))
                               (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6
                               F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); try lia; try assumption.
      exact (L_avail had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV E HM).
    -  
      apply Z.eqb_neq in E. destruct HM as (HAV & IK).
      apply (GzZrC5.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzDcL0.drest hk f had ret acc (0, g)) (fun r => GzDcL0.dtail tgt r))).
      { cbv beta. unfold dprogS. rewrite GzDcL0.dloop_S. rewrite (proj2 (Z.eqb_neq _ _) E). reflexivity. }
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDcW.decomp_head_inflate ra spk gp tp t0 t1 t2 (wz ret) a0 a1 a2 a3 a4 a5 a6 a7
                               (sx32 (wz had)) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6
                               F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); try lia; try assumption.
      exact (L_infl' had ret acc g m st d LBL fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV ltac:(lia) IK).
  Qed.
End DLoop.
