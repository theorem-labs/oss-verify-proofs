(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzCloseM GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzCompRunPf GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunNoWf GzCompRunNoWf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSeqDP.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzOpenS TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzRpresFreshP GzFpKeepSP GzBmapLawsP GzKeepSeqP GzFpResultInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCloseSU GzWriteAtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS GzCloseWCalleeS GzCloseCalleeAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseLeafPfU GzCloseRWalkU.
Import ListNotations.
Open Scope Z_scope.

 
Local Notation nodup_cons_notin := GzCloseRWalkU.nodup_cons_notin.
Local Notation nodup_app_r := GzCloseRWalkU.nodup_app_r.
Local Notation nodup_app_disj := GzCloseRWalkU.nodup_app_disj.
Local Notation existsb_notin := GzCloseRWalkU.existsb_notin.
Local Notation fp_single := GzCloseRWalkU.fp_single.
Local Notation msg_blks := GzCloseRWalkU.msg_blks.
Local Notation msglog := GzCloseRWalkU.msglog.
Local Notation zseq_cps := GzCloseRWalkU.zseq_cps.
Local Notation zliftS_run_eq := GzCloseRWalkU.zliftS_run_eq.
Local Notation sx32_big := GzCloseRWalkU.sx32_big.
Local Notation magree1 := GzCloseRWalkU.magree1.

Local Ltac to_evtU :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Lemma gzrep_wfieldsU : forall gz_defrep gz_infrep m L p g, gzrep psegsUS gz_defrep gz_infrep m L p g ->
  rw_cells psegsUS m (p + 64) [C4 (Z_to_bv 64 (gz_direct g))]
  /\ rw_cells psegsUS m (p + 112) [C8 (Z_to_bv 64 (gz_skip g))].
Proof.
  intros gz_defrep gz_infrep m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                  & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
  unfold gz_cells in CL.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m p [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx);
                                                   c8 (gz_pos g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + Z.of_nat (4 + (4 + (8 + (8 + 0))))) with (p + 24) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 24) [c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 24 + Z.of_nat (4 + (4 + (8 + (4 + 0))))) with (p + 44) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 44) [c4 (gz_want g)] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 44 + Z.of_nat (4 + 0)) with (p + 48) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 48) [c8 ia; c8 oa] _)) in CL.
  destruct CL as [_ CL]. cbn [cells_size csize c4 c8] in CL.
  replace (p + 48 + Z.of_nat (8 + (8 + 0))) with (p + 64) in CL by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 64)
           [c4 (gz_direct g); c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
            c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
            c4 (gz_level g); c4 (gz_strategy g);
            c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn); c8 (gz_skip g)] _)) in CL.
  destruct CL as [C64 _].
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 64) [c4 (gz_direct g)] _)) in C64.
  destruct C64 as [CD C64]. cbn [cells_size csize c4 c8] in C64.
  replace (p + 64 + Z.of_nat (4 + 0)) with (p + 68) in C64 by lia.
  apply (proj1 (Malloc_ifaceP.rw_cells_app psegsUS m (p + 68)
           [c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
            c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
            c4 (gz_level g); c4 (gz_strategy g);
            c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn)] _)) in C64.
  destruct C64 as [_ CS]. cbn [cells_size csize c4 c8] in CS.
  replace (p + 68 + Z.of_nat (4 + (4 + (4 + (8 + (4 + (4 + (4 + (4 + (4 + (4 + 0))))))))))) with (p + 112) in CS by lia.
  exact (conj CD CS).
Qed.



Module OwnKeepW.
  Import -(notations) DslBytes DslState.
  Import -(notations) ZIface.
  Import -(notations) DslZlibS.
  Import ZHooksS.
  Open Scope dmd_scope.

  #[local] Abbreviation DS := (dstate bptr zt zobj).
  #[local] Abbreviation BLs := (list (N * (bptr * Z))).

   
  Definition gz_ownkeep (own : list N) (d d' : DS) : Prop :=
    forall (x : N) (e : bptr * Z), ~ In x own ->
      blk_lookup x (d_blocks d) = Some e -> blk_lookup x (d_blocks d') = Some e.

  Lemma lookup_brems_notin : forall F (bl : BLs) x, ~ In x F -> List.NoDup (map fst bl) ->
    blk_lookup x (LibBlkMap.brems F bl) = blk_lookup x bl.
  Proof.
    induction F as [|b F IH]; intros bl x NI ND; cbn [LibBlkMap.brems]; [reflexivity|].
    rewrite LibBlkMap.brem_remove.
    rewrite (IH (blk_remove b bl) x (fun H => NI (or_intror H)) (ZliftSRefileP.rf_remove_nodup b bl ND)).
    apply GzKeepSeqP.lookup_remove_ne_k. intros E. apply NI. left. exact (eq_sym E).
  Qed.

  Section OwnKeep.
    Context {St : Type}.
    Variable dmalloc : Z -> Monad.M St (option bptr).
    Variable dfree : bptr -> Monad.M St unit.
    #[local] Abbreviation GH := (gzhooks zgS).

    Lemma zliftS_ownkeep_core : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n : Z) (d : DS) (own : list N)
        (s : St) (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS)
        (es : list ZHooksD.zev),
      m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
      GzRunS.gz_events_ok (d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
      List.NoDup own -> incl own (map fst (d_blocks d)) ->
      List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb m d) s (fun r s' ms' => Q r s' ms' /\ gz_ownkeep own d (snd r)) ms.
    Proof.
      intros segs A garb m n d own s Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H.
      destruct (GzKeepSeqP.perm_split_incl_k own (map fst (d_blocks d)) NDO ND INC) as (others & Pown).
      assert (NDG : forall x, In x own -> ~ In x others).
      { intros x Hx. apply (ZliftSRefileP.rf_nodup_app_disj own others x); [|exact Hx].
        exact (Permutation.Permutation_NoDup Pown ND). }
      assert (OWNLT : forall x, In x own -> Z.of_N x < d_alloc_n d).
      { intros x Hx. pose proof (INC x Hx) as Hb0.
        apply in_map_iff in Hb0. destruct Hb0 as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
        rewrite Forall_forall in LT. exact (LT _ Hy). }
      assert (LV : ZcLift.mleaves (ZliftSRefileP.rf_post (d_blocks d) own others (d_alloc_n d) (d_alloc_n d + n) own es d)
                                  (replayD dmalloc dfree es) d).
      { apply (ZliftSRefileP.rf_replay dmalloc dfree (d_blocks d) own others (d_alloc_n d) (d_alloc_n d + n) ND LT T0 TR
                 OWNLT NDG es (d_alloc_n d) 0%nat [] [] [] own own d).
        - apply Permutation.Permutation_refl.
        - exact Pown.
        - constructor.
        - intros x [].
        - intros x [].
        - intros _. lia.
        - lia.
        - reflexivity.
        - apply Permutation.Permutation_refl.
        - exact EV. }
      apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m d a gh' s _ ms E)).
      apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m d a gh' s Q ms E)) in H.
      rewrite EL, rev_involutive in H |- *.
      eapply ZcLift.implMD_bind_contP; [exact LV| exact H|].
      intros u D' s' ms' HPOST H'.
      unfold ZliftSRefileP.rf_post in HPOST. destruct HPOST as [_ (F & nb & rest & P1 & _ & _ & FR & EB & _)].
      apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_r in H'.
      change (evt segs (Q (a, ZliftSKitP.zexit gh' D') s') ms') in H'.
      change (evt segs (fun ms0 => Q (a, ZliftSKitP.zexit gh' D') s' ms0 /\ gz_ownkeep own d (ZliftSKitP.zexit gh' D')) ms').
      eapply evt_mono; [exact H'|]. intros ms0 HQ. split; [exact HQ|].
      assert (EB' : d_blocks (ZliftSKitP.zexit gh' D') = d_blocks D') by reflexivity.
      intros x e Hx Hl. rewrite EB', EB.
      assert (XLT : Z.of_N x < d_alloc_n d).
      { pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ Hl) as Hin. apply in_map_iff in Hin.
        destruct Hin as [[y q] [Ey Hy]]. cbn in Ey. subst y. rewrite Forall_forall in LT. exact (LT _ Hy). }
      assert (NIn : ~ In x (map fst nb)) by (intros Hin; pose proof (FR x Hin); lia).
      rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn).
      assert (NF : ~ In x F).
      { intros HF. apply Hx. apply (Permutation.Permutation_in _ (Permutation.Permutation_sym P1)).
        apply in_or_app. left. exact HF. }
      rewrite (lookup_brems_notin F (d_blocks d) x NF ND). exact Hl.
    Qed.

     
    Lemma zliftS_keeps_runL_nowf : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n j : Z)
        (d : DS) (own : list N) (R : A -> list N -> Prop) (s : St)
        (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      GzRunNoWf.gz_runL_nowf n j garb m own R ->
      List.NoDup own -> incl own (map fst (d_blocks d)) ->
      List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb m d) s
        (fun r s' ms' => (Q r s' ms' /\ GzKeepSeqP.gz_oldkeep d (snd r)) /\ gz_ownkeep own d (snd r)) ms.
    Proof.
      intros segs A garb m n j d own R s Q ms HRUN NDO INC ND LT T0 TR H.
      destruct (HRUN (gs0 d)) as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _).
      cbn [gs_log gs0] in EL. rewrite app_nil_r in EL.
      cbn [gs_tick gs0] in EV.
      apply (zliftS_ownkeep_core segs A garb m n d own s _ ms a gh' es E EL EV EN NDO INC ND LT T0 TR).
      exact (GzKeepSeqP.zliftS_oldkeep_core dmalloc dfree segs A garb m n d own s Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H).
    Qed.

     
    Lemma zliftS_keeps_runLd_nowf : forall (segs : list Segment) A garb (m : GH -> SM zgS A) (n : A -> Z) (j N0 : Z)
        (d : DS) (own : list N) (R : A -> list N -> Prop) (s : St)
        (Q : A * DS -> St -> machine_state -> Prop) (ms : machine_state),
      GzRunNoWf.gz_runLd_nowf n j garb m own R -> (forall a, n a <= N0) ->
      List.NoDup own -> incl own (map fst (d_blocks d)) ->
      List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
      0 <= d_alloc_n d -> d_alloc_n d + N0 <= 2^32 ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms ->
      implM segs (zliftS dmalloc dfree garb m d) s
        (fun r s' ms' => (Q r s' ms' /\ GzKeepSeqP.gz_oldkeep d (snd r)) /\ gz_ownkeep own d (snd r)) ms.
    Proof.
      intros segs A garb m n j N0 d own R s Q ms HRUN NB NDO INC ND LT T0 TR H.
      destruct (HRUN (gs0 d)) as (a & gh' & es & E & EL & _ & _ & EV & _ & EN & _).
      cbn [gs_log gs0] in EL. rewrite app_nil_r in EL.
      cbn [gs_tick gs0] in EV.
      assert (EN' : Z.of_nat (GzRunS.gz_ntick es) <= N0) by (pose proof (NB a); lia).
      apply (zliftS_ownkeep_core segs A garb m N0 d own s _ ms a gh' es E EL EV EN' NDO INC ND LT T0 TR).
      exact (GzKeepSeqP.zliftS_oldkeep_core dmalloc dfree segs A garb m N0 d own s Q ms a gh' es E EL EV EN' NDO INC ND LT T0 TR H).
    Qed.
  End OwnKeep.
End OwnKeepW.

 
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
Definition gzw_res (r ret1 : Z) : Z := if r =? -1 then -1 else ret1.
Definition gzw_k7 (g : gzst) (r ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (gzw_res r ret1)).
Definition gzw_k5 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_close hk (gz_fd g)) (fun r => gzw_k7 g r ret1 hk).
Definition gzw_k4 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ => gzw_k5 g ret1 hk).
Definition gzw_k3 (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ => gzw_k4 g ret1 hk).

Definition gzw_k2 (g : gzst) (bi : N) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bi) (fun _ => gzw_k3 g ret1 hk).
Definition gzw_k1 (g : gzst) (bo bi : N) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (ZHooksS.gh_free hk bo) (fun _ => gzw_k2 g bi ret1 hk).
Definition gzw_prog (g : gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (bo bi : N) (ret1 : Z)
  : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzCloseM.gzc_strm_end hk (GzDef z ds)) (fun _ => gzw_k1 g bo bi ret1 hk).
 
Definition gzw_sizeblk (g : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS unit :=
  if gz_size g =? 0 then ZIface.sret tt
  else ZIface.sbind (if gz_direct g =? 0
                     then ZIface.sbind (GzCloseM.gzc_strm_end hk (gz_strm g)) (fun _ => GzCloseM.gzc_free_buf hk (gz_out g))
                     else ZIface.sret tt)
                    (fun _ => GzCloseM.gzc_free_buf hk (gz_in g)).
Definition gzw_tail_m (g : gzst) (ret1 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (gzw_sizeblk g hk) (fun _ => gzw_k3 g ret1 hk).

 
Lemma run_dend : forall t sc cf sy e l z ds, Deflate.deflateStateCheck ds = false ->
  GzCloseM.gzc_strm_end HK0 (GzDef z ds) (ZHooksS.mkGS t sc cf sy e l)
  = Prog.MRet (tt, ZHooksS.mkGS t sc cf sy e (map ZHooksD.ZF (gz_def_blks ds) ++ l)).
Proof.
  intros t sc cf sy e l z ds ISC. unfold GzCloseM.gzc_strm_end, Deflate.deflateEnd_m, Deflate.deflateEnd_core,
    Deflate.try_free, gz_def_blks, gz_oblk. rewrite ISC.
  destruct (DeflateState.ds_window_blk ds), (DeflateState.ds_prev_blk ds), (DeflateState.ds_head_blk ds),
    (DeflateState.ds_pending_buf_blk ds); reflexivity.
Qed.

Section RunsW.
  Variables (t sc : Z) (cf : list Z) (sy : SysState.sysS) (e : Z) (l : list ZHooksD.zev).
  Variables (g : gzst) (ret1 r e' : Z) (sy' : SysState.sysS).
  Hypothesis SC : SysState.sys_close sy e (gz_fd g) = (r, e', sy').
  Lemma runw_k3 : gzw_k3 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseRWalkU.msglog g) ++ l)).
  Proof using SC.
    unfold gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseRWalkU.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_k2 : forall bi, gzw_k2 g bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseRWalkU.msglog g ++ [ZHooksD.ZF bi]) ++ l)).
  Proof using SC.
    intros bi. unfold gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseRWalkU.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_k1 : forall bo bi, gzw_k1 g bo bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e'
                   ((ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: GzCloseRWalkU.msglog g
                     ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]) ++ l)).
  Proof using SC.
    intros bo bi. unfold gzw_k1, gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h, GzCloseRWalkU.msglog.
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
   
  Lemma runw_prog_eq : forall z ds bi si bo so, gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
    Deflate.deflateStateCheck ds = false -> gz_in g = Some (bi, si) -> gz_out g = Some (bo, so) ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_prog g z ds bo bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros z ds bi si bo so SZ D0 EST ISC EIN EOUT.
    unfold gzw_tail_m, gzw_sizeblk, gzw_prog, GzCloseM.gzc_free_buf.
    rewrite EST, EIN, EOUT. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZ).
    rewrite D0. cbn [Z.eqb].
    unfold ZIface.sbind. cbv beta.
    rewrite !(run_dend t sc cf sy e l z ds ISC).
    cbn -[gzw_k3]. reflexivity.
  Qed.
  Lemma runw_prog_d1 : forall bi si, gz_size g <> 0 -> gz_direct g <> 0 -> gz_in g = Some (bi, si) ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_k2 g bi ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros bi si SZ D1 EIN.
    unfold gzw_tail_m, gzw_sizeblk, gzw_k2, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzCloseM.gzc_free_buf, GzErrorS.gz_msg_free_h.
    rewrite EIN. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SZ).
    replace (gz_direct g =? 0) with false by (symmetry; apply Z.eqb_neq; exact D1).
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_prog0 : gz_size g = 0 ->
    gzw_tail_m g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l) = gzw_k3 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l).
  Proof using SC.
    intros SZ. unfold gzw_tail_m, gzw_sizeblk, gzw_k3, gzw_k4, gzw_k5, gzw_k7, GzErrorS.gz_msg_free_h.
    rewrite SZ. cbn [Z.eqb].
    destruct (gz_msg_freed g); cbn -[SysState.sys_close]; unfold ZHooksS.sys_step; rewrite SC; reflexivity.
  Qed.
  Lemma runw_k7 : forall r0, gzw_k7 g r0 ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r0 ret1, ZHooksS.mkGS t sc cf sy e ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using. intros r0. reflexivity. Qed.
  Lemma runw_k5 : gzw_k5 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g)] ++ l)).
  Proof using SC. unfold gzw_k5, gzw_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
  Lemma runw_k4 : gzw_k4 g ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
    = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' ([ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)] ++ l)).
  Proof using SC. unfold gzw_k4, gzw_k5, gzw_k7. cbn -[SysState.sys_close]. unfold ZHooksS.sys_step. rewrite SC. reflexivity. Qed.
End RunsW.



Lemma tail_run_all : forall g2 ret1 t sc cf sy e r e' sy',
  SysState.sys_close sy e (gz_fd g2) = (r, e', sy') -> GzWriteRun.gz_wokw g2 ->
  exists lg, forall l, gzw_tail_m g2 ret1 HK0 (ZHooksS.mkGS t sc cf sy e l)
                       = Prog.MRet (gzw_res r ret1, ZHooksS.mkGS t sc cf sy' e' (lg ++ l)).
Proof.
  intros g2 ret1 t sc cf sy e r e' sy' SC [WK WX].
  pose proof WK as (_ & _ & _ & HD & _ & _ & _ & _ & _ & H1).
  pose proof WX as (_ & XB & _).
  destruct (Z.eq_dec (gz_size g2) 0) as [SZ|SZ].
  - exists (ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseRWalkU.msglog g2). intros l.
    rewrite (runw_prog0 t sc cf sy e l g2 ret1 r e' sy' SC SZ). exact (runw_k3 t sc cf sy e l g2 ret1 r e' sy' SC).
  - destruct (H1 SZ) as (_ & (bi & bs & EIN & _) & _ & _ & HD0).
    destruct HD as [D0|D1].
    + destruct (HD0 D0) as (bo & os & z & ds & q & EOUT & _ & _ & EST & _).
      assert (ISC : Deflate.deflateStateCheck ds = false) by exact (proj1 (XB z ds EST)).
      exists ((ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseRWalkU.msglog g2
                ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]) ++ map ZHooksD.ZF (gz_def_blks ds)). intros l.
      rewrite (runw_prog_eq t sc cf sy e l g2 ret1 r e' sy' SC z ds bi bs bo os SZ D0 EST ISC EIN EOUT).
      unfold gzw_prog, ZIface.sbind. rewrite (run_dend t sc cf sy e l z ds ISC). cbn [Prog.mbind].
      rewrite (runw_k1 t sc cf sy e (map ZHooksD.ZF (gz_def_blks ds) ++ l) g2 ret1 r e' sy' SC bo bi).
      rewrite <- app_assoc. reflexivity.
    + exists (ZHooksD.ZF (gz_self g2) :: ZHooksD.ZF (gz_path_blk g2) :: GzCloseRWalkU.msglog g2 ++ [ZHooksD.ZF bi]).
      intros l. assert (DN : gz_direct g2 <> 0) by lia.
      rewrite (runw_prog_d1 t sc cf sy e l g2 ret1 r e' sy' SC bi bs SZ DN EIN).
      exact (runw_k2 t sc cf sy e l g2 ret1 r e' sy' SC bi).
Qed.

 
Lemma granted_geW : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma kept_freshW : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (granted_geW es t [] own b Ht Hb EV H).
Qed.



Lemma comp_x_full_r : forall g flush, GzWriteRun.gz_wokw g -> 0 <= flush <= 5 ->
  GzRunNoWf.gz_runL_nowf 8 8 ZHooksD.G0
    (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] flush) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g (fst (fst r), snd (fst r)) kept /\ (fst (fst r) = 0 \/ fst (fst r) = -1)).
Proof.
  intros g flush WW FL. destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  2: { apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntk 8 8);
         [intros r; pose proof (GzCompRunPf.ntk_le1 r); lia|].
       eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (j := 1);
         [lia | | apply GzCompRunNoWf.comp_x_nz_nowf; [exact WW | exact FL | exact NZ | apply Permutation.Permutation_refl]].
       intros r kept (W & P & C & _ & D). split; [lia|]. split.
       - unfold GzWriteRun.wrel. cbn [snd]. split; [exact W|].
         split; [exact P | split; [exact (proj1 C) | exact (GzCompRunPf.cr_s32 _ _ C)]].
       - destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D]. }
  assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ).
  unfold GzWrite_m.gz_comp_x. rewrite E. cbv beta iota.
  eapply (GzRunNoWf.gz_runL_bindN_nowf 7 7 1 1);
    [lia | lia | lia | apply GzCompRunNoWf.init_runL6_nowf; [exact WW | exact SZ] |].
  intros [r0 g1] kept (WR & RS & SK & PS & HV). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK, PS, HV.
  destruct WR as (W1 & P1 & S1 & E1).
  destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
  - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [| right; reflexivity].
    unfold GzWriteRun.wrel. cbn [fst snd]. split; [exact W1|].
    split; [exact P1 | split; [exact S1 | exact E1]].
  - apply (GzCompRunNoWf.gz_runL_of_runLd_nowf GzCompRunPf.ntk 1 1); [exact GzCompRunPf.ntk_le1|].
    eapply GzCompRunNoWf.runLd_weaken_rel_nowf;
      [apply Z.le_refl | | exact (GzCompRunNoWf.comp_k_runLd_nowf g1 flush kept W1 FL P1)].
    intros r k' (W & P & C & _ & D). split; [lia|]. split.
    + unfold GzWriteRun.wrel. cbn [snd]. split; [exact W|]. split; [exact P|].
      split; [rewrite (proj1 C); exact S1 | intros H; exact (GzCompRunPf.cr_s32 _ _ C (E1 H))].
    + destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.



Lemma comp_run_at : forall g (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj), GzWriteRun.gz_wokw g ->
  exists x gh' es,
    GzWrite_m.gz_comp_x HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g [] 4 (ZHooksS.gs0 d) = Prog.MRet (x, gh')
    /\ ZHooksS.gs_log gh' = rev es
    /\ ZHooksS.gs_sched32 gh' = DState.d_sched32 d /\ ZHooksS.gs_cfg gh' = DState.d_cfg d
    /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es
    /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
    /\ Z.of_nat (GzRunS.gz_ntick es) <= (if gz_size g =? 0 then 8 else 1)
    /\ GzWriteRun.wrel g (fst (fst x), snd (fst x)) (GzRunS.gz_kept (gz_blks g) es)
    /\ (fst (fst x) = 0 \/ fst (fst x) = -1).
Proof.
  intros g d WW. destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - destruct (comp_x_full_r g 4 WW ltac:(lia) (ZHooksS.gs0 d)) as (x & gh' & es & E & L & S & C & EV & T & N & _ & _ & R & RR).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L, S, C, EV, T.
    rewrite app_nil_r in L. rewrite SZ. cbn [Z.eqb].
    exists x, gh', es. repeat (split; [assumption|]). exact RR.
  - destruct (GzCompRunNoWf.comp_x_nz_nowf g 4 (gz_blks g) WW ltac:(lia) NZ (Permutation.Permutation_refl _) (ZHooksS.gs0 d))
      as (x & gh' & es & E & L & S & C & EV & T & N & _ & _ & (W & P & Cr & _ & D)).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L, S, C, EV, T.
    rewrite app_nil_r in L. replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
    exists x, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
    split; [exact T|]. split; [pose proof (GzCompRunPf.ntk_le1 x); lia|]. split.
    + unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P | split; [exact (proj1 Cr) | exact (GzCompRunPf.cr_s32 _ _ Cr)]].
    + destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.



Lemma zero_fine_r : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
  GzRunNoWf.gz_runLd_nowf (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
    (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
    (fun r kept => GzWriteRun.wrel g r kept /\ (fst r = 0 \/ fst r = -1)).
Proof.
  intros g WW SKP. unfold GzWrite_m.gz_zero_m.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  - assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ). rewrite E. cbv beta iota.
    eapply (GzCompRunNoWf.runLd_bind_add_nowf (fun _ => 7) 7 (fun a b => (if gz_size (snd b) =? 0 then 7 else 8) - 7) 1);
      [lia | intros; cbv beta; lia
      | apply GzCompRunNoWf.gz_runLd_of_runL_nowf; apply GzCompRunNoWf.init_runL6_nowf; [exact WW | exact SZ] |].
    intros [r0 g1] kept (WR & RS & SK1 & PS1 & HV1). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK1, PS1, HV1.
    destruct WR as (W1 & P1 & S1 & ES1).
    destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
    + cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
      apply GzCompRunNoWf.runLd_ret_nowf; [cbn [snd]; rewrite SZ1, Z.eqb_refl; lia | lia |].
      split; [| right; reflexivity]. unfold GzWriteRun.wrel. cbn [snd]. split; [exact W1|].
      split; [exact P1 | split; [exact S1 | exact ES1]].
    + cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
      eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (j := 1);
        [lia | | apply GzCompRunNoWf.zero_rest_nowf; [exact W1 | exact NZ1 | exact P1]].
      intros r k' (W & P' & S & Z & ER & BN & D). cbv beta. split.
      * rewrite Z. destruct (gz_size g1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; contradiction|].
        pose proof (GzCompRunPf.ntz_le1 r); lia.
      * split.
        -- unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P'|].
           split; [rewrite S; exact S1 | intros H; exact (ER (ES1 H))].
        -- destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
  - assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ). rewrite E. cbv beta iota.
    eapply (GzCompRunNoWf.runLd_bind_add_nowf (fun _ => 0) 0 (fun a b => if gz_size (snd b) =? 0 then 7 else 8) 8);
      [lia | intros; cbv beta; lia
      | apply GzCompRunNoWf.runLd_ret_nowf with (R := fun a kept => a = (0, g) /\ kept = gz_blks g);
        [lia | lia | split; reflexivity] |].
    intros a kept (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply GzCompRunNoWf.runLd_weaken_rel_nowf with (j := 1);
      [lia | | apply GzCompRunNoWf.zero_rest_nowf; [exact WW | exact NZ | apply Permutation.Permutation_refl]].
    intros r k' (W & P' & S & Z & ER & BN & D). cbv beta. split.
    + pose proof (GzCompRunPf.ntz_le1 r). destruct (gz_size (snd r) =? 0); lia.
    + split.
      * unfold GzWriteRun.wrel. split; [exact W|]. split; [exact P' | split; [exact S | exact ER]].
      * destruct D as [(D & _)|(D & _)]; [left; exact D| right; exact D].
Qed.

 
Definition mw_tail (c : Z) (g2 : gzst) (ret0 : Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => gzw_tail_m g2 (if c =? -1 then gz_err g2 else ret0) hk.
Definition mw_ck (ret0 : Z) (x : Z * gzst * list Z) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => let '(c, g2, _) := x in mw_tail c g2 ret0 hk.
Definition mw_zk (rz : Z * gzst) : GH -> ZIface.SM ZHooksS.zgS Z :=
  fun hk => ZIface.sbind (GzCloseM.gzc_comp hk (snd rz) 4)
              (fun rc2 => let '(c, g2) := rc2 in mw_tail c g2 (if fst rz =? -1 then gz_err (snd rz) else 0) hk).
Local Notation compx g := (fun hk : GH => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 4).
Local Notation zerom g := (fun hk : GH => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).

 
Lemma compx_of_m : forall g flush gh rg gh',
  GzWrite_m.gz_comp_m HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g flush gh = Prog.MRet (rg, gh') ->
  exists e, GzWrite_m.gz_comp_x HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g [] flush gh = Prog.MRet ((fst rg, snd rg, e), gh').
Proof.
  intros g flush gh rg gh' H. unfold GzWrite_m.gz_comp_m, ZIface.sbind in H.
  destruct (GzWrite_m.gz_comp_x HK0 (GzErrorS.gz_error_h HK0) StrError.strerror_m g [] flush gh) as [[[[r g2] e] gh2]|bs k|c|k];
    cbn in H; try discriminate.
  injection H as <- <-. exists e. reflexivity.
Qed.

 
Lemma mw_skip0_eq : forall g gh x gh', gz_skip g = 0 -> compx g HK0 gh = Prog.MRet (x, gh') ->
  GzCloseM.gzclose_w_m HK0 g gh = mw_ck 0 x HK0 gh'.
Proof.
  intros g gh [[c g2] e] gh' SK E. cbv beta in E. unfold GzCloseM.gzclose_w_m. rewrite SK. cbn [Z.eqb].
  unfold GzCloseM.gzc_comp, GzWrite_m.gz_comp_m, ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
  rewrite E. reflexivity.
Qed.
Lemma mw_skip0_form : forall g gh x gh', compx g HK0 gh = Prog.MRet (x, gh') ->
  ZIface.sbind (compx g HK0) (fun a => mw_ck 0 a HK0) gh = mw_ck 0 x HK0 gh'.
Proof. intros g gh x gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma mw_skip1_eq : forall g gh rz gh', gz_skip g <> 0 -> zerom g HK0 gh = Prog.MRet (rz, gh') ->
  GzCloseM.gzclose_w_m HK0 g gh = mw_zk rz HK0 gh'.
Proof.
  intros g gh [r g1] gh' SK E. cbv beta in E. unfold GzCloseM.gzclose_w_m.
  replace (gz_skip g =? 0) with false by (symmetry; apply Z.eqb_neq; exact SK).
  unfold GzCloseM.gzc_zero, ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
  rewrite E. reflexivity.
Qed.
Lemma mw_skip1_form : forall g gh rz gh', zerom g HK0 gh = Prog.MRet (rz, gh') ->
  ZIface.sbind (zerom g HK0) (fun a => mw_zk a HK0) gh = mw_zk rz HK0 gh'.
Proof. intros g gh rz gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma mw_zk_eq : forall rz gh x gh', compx (snd rz) HK0 gh = Prog.MRet (x, gh') ->
  mw_zk rz HK0 gh = mw_ck (if fst rz =? -1 then gz_err (snd rz) else 0) x HK0 gh'.
Proof.
  intros [r g1] gh [[c g2] e] gh' E. cbv beta in E. cbn [fst snd] in E.
  unfold mw_zk, GzCloseM.gzc_comp, GzWrite_m.gz_comp_m, ZIface.sbind, ZIface.sret.
  cbn [Prog.mbind fst snd]. rewrite E. reflexivity.
Qed.
Lemma mw_ck_form : forall g1 ret0 gh x gh', compx g1 HK0 gh = Prog.MRet (x, gh') ->
  ZIface.sbind (compx g1 HK0) (fun a => mw_ck ret0 a HK0) gh = mw_ck ret0 x HK0 gh'.
Proof. intros g1 ret0 gh x gh' E. cbv beta in E |- *. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma alu_w : forall r ret1, (r = 0 \/ r = -1) ->
  Z_to_bv 64 (Z.lor (Z.land (bv_swrap 32 (Z.b2z (Z.land r 18446744073709551615 <? 18446744073709551615) + -1))
                       18446744073709551615) (Z.land ret1 18446744073709551615))
  = Z_to_bv 64 (gzw_res r ret1).
Proof.
  intros r ret1 [-> | ->]; unfold gzw_res.
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land 0 18446744073709551615 <? 18446744073709551615) + -1)) 18446744073709551615)
      with 0.
    rewrite Z.lor_0_l. exact (Z_to_bv_land64 ret1).
  - change (Z.land (bv_swrap 32 (Z.b2z (Z.land (-1) 18446744073709551615 <? 18446744073709551615) + -1)) 18446744073709551615)
      with 18446744073709551615.
    assert (E : Z.lor 18446744073709551615 (Z.land ret1 18446744073709551615) = 18446744073709551615).
    { change 18446744073709551615 with (Z.ones 64). apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec, Z.land_spec.
      destruct (Z.lt_ge_cases n 64) as [L|L].
      - rewrite Z.ones_spec_low by lia. reflexivity.
      - rewrite !Z.ones_spec_high by lia. rewrite andb_false_r. reflexivity. }
    rewrite E. cbn [Z.eqb Pos.eqb]. rewrite <- (Z_to_bv_land64 (-1)). reflexivity.
Qed.

Section GzCloseWWalk.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : (word -> option byte) -> (N -> option block) -> Z -> gzst -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.    

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RHEAP_TLS0 : forall st LB m a, RHEAP st LB m -> GzCallP.gz_in_blks LB a ->
    ~ (bv_unsigned (Z_to_bv 64 RATPS) - 48 <= a < bv_unsigned (Z_to_bv 64 RATPS) - 40).
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS psegsUS AddrUS.d_fabsent RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS psegsUS AddrUS.d_fabsent RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS AddrUS.d_fabsent sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc AddrUS.d_fabsent RATPS.
   
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
   
  Hypothesis GZ_BMAP_LOOKUP : forall bl LBL x k, lbl_relS bl LBL -> bmapS bl LBL x = Some k -> ZHooksD.blk_lookup x bl <> None.
   
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
  Hypothesis FKS : GzFpKeepSP.GZ_FP_KEEP_S RHEAP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RPOS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
   
  Hypothesis BINJ : forall bl (LBL : list block) x y k, lbl_relS bl LBL -> List.NoDup (map fst bl) ->
    List.NoDup (map blk_id LBL) -> bmapS bl LBL x = Some k -> bmapS bl LBL y = Some k -> x = y.

   
  Local Notation cpre_lower := (@GzCloseRWalkU.cpre_lower rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0).
  Local Notation keep_frame := (GzCloseRWalkU.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
    GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE).
  Local Notation keep_blk := (GzCloseRWalkU.keep_blk RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
    GZ_RPRES_BLK GZ_HEAP_APART_XSYS).
  Local Notation inv_init := (@GzCloseRWalkU.inv_init rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK).
  Local Notation inv_extend := (@GzCloseRWalkU.inv_extend rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_TRANS
    GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT).
  Local Notation pre_k := (@GzCloseRWalkU.pre_k rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
    GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT GZ_PRELRO_RPRES
    GZ_TLS_CLIENT GZ_RHEAP_TLS0).
  Local Notation tsys_cpost := (@GzCloseRWalkU.tsys_cpost rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE
    GZ_TSYS_BELOW).
  Local Notation cpost_weaken := (GzCloseRWalkU.cpost_weaken RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN).

   
  Variables (Dz Tz Dc Tc Tb Tg FREE_STACK_SU DEND_STACK_SU GZERROR_STACK_SU : Z).
  Hypothesis HB : 0 <= Dz /\ 0 <= Dc /\ 0 <= Tz /\ 0 <= Tc /\ 0 <= Tb /\ 0 <= Tg
    /\ Dz + 32 <= GzCloseS.GZCLOSE_STACK_S /\ Dc + 32 <= GzCloseS.GZCLOSE_STACK_S
    /\ Tz <= GzCloseM.GZCLOSE_TICKS_S /\ Tc <= GzCloseM.GZCLOSE_TICKS_S
    /\ 8 + Tb <= GzCloseM.GZCLOSE_TICKS_S /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S
    /\ 7 + 8 + Tg <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HDFR : 0 <= FREE_STACK_SU /\ FREE_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDDE : 0 <= DEND_STACK_SU /\ DEND_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HDGE : 0 <= GZERROR_STACK_SU /\ GZERROR_STACK_SU + 32 <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis HZERO : @GzWriteAtSU.zzero_at5U rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    gz_defrep gz_infrep Dz Tz.
  Hypothesis HCOMP0 : @GzWriteAtSU.zcomp_at5U rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep Dc Tc.
  Hypothesis HCOMPB : @GzWriteAtSU.zcomp_at5U_bufs rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep Dc Tb.
  Hypothesis HDEND : @GzCloseWCalleeS.dend_gz_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS gz_defrep AddrUS.f_deflateEnd DEND_STACK_SU.
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrUS.f_free FREE_STACK_SU.
  Hypothesis HGERR : @GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS
    sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS AddrUS.f_gz_error GZERROR_STACK_SU (fun p => 0 < p /\ p mod 8 = 0) Tg.
  Hypothesis HCLOSE : TrampSysStmtSU.tramp_sys_closeSU_stmt.

  Local Notation frame_not_xsys := (@GzCloseRWalkU.frame_not_xsys rc RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    GZ_SCHED_BELOW).
  Local Notation tls_ok := (GzCloseRWalkU.tls_ok RHEAP RATPS GZ_RHEAP_TLS0).
  Local Notation lc_step := (GzCloseRWalkU.lc_step bmapS).

  

  Lemma whandle_agree : forall m m' d LBL p g, GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    Frame.wmono psegsUS m m' -> (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> m' (wa a) = m (wa a)) ->
    GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH.
    intros m m' d LBL p g (HM & HR & HH & (W & C) & HI) WMm HA.
    split; [exact HM|]. split.
    { eapply GzStateP.gzrep_agree; [exact FDH| exact FIH| exact HR| exact WMm| intros b _; reflexivity| exact HA]. }
    split; [exact HH|]. split; [split; [exact W|]| exact HI].
    intros SZ. destruct (C SZ) as (b & s & k & Eb & Lk & Hc). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
    eapply rw_cells_agree; [exact Hc| exact WMm|]. intros a Ha. apply HA. left. cbn [cells_size csize c8] in Ha. lia.
  Qed.

   
  Lemma pre_k0 : forall (D' TICKS' TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra RA2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    0 <= D' -> D' + 32 <= GzCloseS.GZCLOSE_STACK_S -> TICKS' <= TICKS ->
    cpre GzCloseS.GZCLOSE_STACK_S TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    stk psegsUS m1 lo (bv_unsigned sp - 32) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc1 lo B.
  Proof.
    intros D' TICKS' TICKS m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 HD0 HD1 HT PRE P1 X1B S1 C1 A1 STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    pose proof (tls_ok st (LB ++ LBL) m tp X1 HR HTP X1B) as X1T.
    pose proof (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  GzCloseS.GZCLOSE_STACK_S TICKS GzCloseS.GZCLOSE_STACK_S TICKS
                  m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
      replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HSP16. }
    apply (cpre_lower GzCloseS.GZCLOSE_STACK_S TICKS 32 D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [lia| exact HD0| lia| exact HT| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply Frame.wmono_refl| exact MI1| exact STK| exact S16| exact RA2E].
  Qed.

   
  Local Ltac kb_keep CPk RHk HTP H H2 m' SELFIN AP OWN :=
    let T := type of H in
    match T with rw_cells ?segs ?mm ?A ?cs =>
        assert (H2 : rw_cells segs m' A cs)
          by (apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ A cs CPk RHk HTP); [| exact H];
              intros a Hza; cbn [cells_size csize] in Hza; split;
              [apply SELFIN; lia| intros Hx; repeat destruct Hx as [Hx|Hx];
               first [exact (GzCloseRWalkU.not_owned_fp _ _ _ _ a AP OWN ltac:(lia) Hx)| lia]])
    end.
  Local Ltac kb_keep1 CPk RHk HTP H H2 m' SELFIN AP Lk BK OWN :=
    let T := type of H in
    match T with rw_cells ?segs ?mm ?A ?cs =>
        assert (H2 : rw_cells segs m' A cs)
          by (apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ A cs CPk RHk HTP); [| exact H];
              intros a Hza; cbn [cells_size csize] in Hza; split;
              [apply SELFIN; lia| intros Hx; apply (GzCloseRWalkU.fp_single _ _ _ _ a Lk BK) in Hx;
               exact (GzCloseRWalkU.not_owned_fp _ _ _ _ a AP OWN ltac:(lia) Hx)])
    end.

  

  Lemma gzw_tail2 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B TB : Z)
      (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 pc : word) (F3 : bvmap 5 word)
      (fc3 : bv 32) (m4 : mem) (st3 : PState) (d3 : DS) (LBL3 : list block) (X3 : Z -> Prop)
      (kS kp : block) (pa ma ret1 r e' : Z) (sy' : SysState.sysS) (jk : list byte),
    pc = Z_to_bv 64 (AddrUS.f_gzclose_w + 144) ->
    0 < p -> p mod 8 = 0 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
    Tg <= TB ->
    cpre GzCloseS.GZCLOSE_STACK_S TB m st d LB LBL ra sp tp fc lo B ->
    gz_apart (GzCloseS.gzc_L bmapS d LBL) g p ->
    (forall b1 b2 k1 k2, In b1 (gz_blks g) -> In b2 (gz_blks g) -> GzCloseS.gzc_L bmapS d LBL b1 = Some k1 ->
       GzCloseS.gzc_L bmapS d LBL b2 = Some k2 -> blk_id k1 = blk_id k2 -> b1 = b2) ->
    bmapS (DState.d_blocks d) LBL (gz_self g) = Some kS -> blk_addr kS = p -> 248 <= blk_size kS -> In kS LBL ->
    bmapS (DState.d_blocks d) LBL (gz_path_blk g) = Some kp -> blk_addr kp = pa -> In kp LBL ->
    SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) = (r, e', sy') ->
    cpost sp tp LB LBL X3 lo m st3 d3 m4 LBL3 fc3 B ->
    (forall a, X3 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall a, X3 a -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                       \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a) ->
    (forall k, In k LBL -> In k LBL3 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k) ->
    DState.d_t d3 = DState.d_t d -> DState.d_alloc_n d3 = DState.d_alloc_n d ->
    DState.d_sched32 d3 = DState.d_sched32 d -> DState.d_cfg d3 = DState.d_cfg d ->
    rw_cells psegsUS m4 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
    stk psegsUS m4 lo (bv_unsigned sp - 32) ->
    rw_cells psegsUS m4 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))] ->
    rw_cells psegsUS m4 (p + 32) [C8 (Z_to_bv 64 pa)] ->
    rw_cells psegsUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))] ->
    rw_cells psegsUS m4 (p + 128) [C8 (Z_to_bv 64 ma)] ->
    msg_ok psegsUS m4 (bmapS (DState.d_blocks d3) LBL3) g ma ->
    GzCloseCalleeS.ids_listed bmapS d3 LBL3 (GzCloseCalleeS.msg_frees g) ->
    (forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL
        /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)) ->
    bmapS (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp -> In kp LBL3 ->
    ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d3) <> None ->
    bmapS (DState.d_blocks d3) LBL3 (gz_self g) = Some kS -> In kS LBL3 ->
    ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d3) <> None ->
    ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g) -> ~ In (gz_self g) (GzCloseCalleeS.msg_frees g) ->
    gz_self g <> gz_path_blk g ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzw_k3 g ret1 hk) d3) st3
      (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 ret1) a03 a13 a23 a33 a43
               a53 a63 a73 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 pc fc3 None m4 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B TB
      ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 pc F3 fc3 m4 st3 d3 LBL3 X3 kS kp pa ma ret1 r e' sy' jk
      HPC Hp Hal ERR FDR R1R HTB CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV3 XB3 XF3 LC3 DT3 DA3 DS3 DC3 FR4 STKc3
      CFD4 CPA4 C1204 C1284 MSG4 MFL MSGF3 BKp3 Ikp3 LKp3 BKS3 IkS3 LKS3 P_NM S_NM SNEP.
    subst pc.
    let x := eval vm_compute in (AddrUS.f_gzclose_w + 144) in change (AddrUS.f_gzclose_w + 144) with x.
    destruct ERR as (ER0 & ER1). destruct FDR as (FD0 & FD1). destruct R1R as (RR0 & RR1).
    pose proof HB as (_ & _ & _ & _ & _ & HTg0 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof CP as CPx. destruct CPx as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & (HTP & _)).
    assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    assert (SPM : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
      by (rewrite unsigned_lit by lia; reflexivity).
    assert (BLW : forall k, In k LBL -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
    { intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Hk))) as (B0 & _ & B1).
      split; lia. }
    assert (SB : p + 248 <= ATOP) by (destruct (BLW kS IkS); lia).
    assert (SELF_IN : In (gz_self g) (gz_blks g)) by (left; reflexivity).
    assert (PATH_IN : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
    assert (SELFIN : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS| lia]. }
    assert (SELFIN3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL3) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS3| lia]. }
    destruct (BLW kp Ikp) as (BP0 & BP1).
    pose proof (proj1 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m kp HRH (in_or_app _ _ _ (or_intror Ikp))))) as BP2.
    pose proof INV3 as INV3'. destruct INV3' as ((_ & _ & _ & RH4 & _) & _).
     
    to_evtU. zstep. zstep. zstep. zstep.
    apply evt_done.
    unfold gzw_k3. cbv beta.
    eapply GzCloseRWalkU.zseq_cps with (l2 := [ZHooksD.ZF (gz_self g); ZHooksD.ZF (gz_path_blk g)]).
    { exact (GzCloseRWalkU.run_msg _ _ _ _ _ [] g). }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT3.
      exact (runw_k4 _ _ _ _ _ l g ret1 r e' sy' SC). }
    eapply implM_mono.
    { eapply HGERR with (LB := LB) (LBL := LBL3) (lo := lo) (B := B) (p := p) (g := g) (ma := ma).
      - rewrite unsigned_lit by lia. reflexivity.
      - split; [exact Hp| exact Hal].
      - rewrite unsigned_lit by lia. reflexivity.
      - rewrite unsigned_lit by lia. reflexivity.
      - exact C1204.
      - lia.
      - exact C1284.
      - exact MSG4.
      - exists kS. split; [exact IkS3|]. split; [exact AkS| exact SkS].
      - intros bq sq kq EQ LQ. destruct (MSGF3 bq sq EQ) as (km & Lkm & _ & BKm3 & OWNm & _).
        rewrite BKm3 in LQ. injection LQ as <-. exact (AP bq km OWNm Lkm).
      - exact MFL.
      - rewrite SPM.
        eapply (pre_k0 GZERROR_STACK_SU Tg TB m st d LB LBL ra _ sp tp fc lo B _ st3 d3 m4 LBL3 fc3);
          [exact (proj1 HDGE)| exact (proj2 HDGE)| exact HTB| exact CP|
           exact INV3| exact XB3| exact DS3| exact DC3| exact DA3| exact STKc3| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u4 d4] st4 ms4 (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d
                           & F4 & fc4 & m5 & LBL4 & E4 & CP4 & FP4 & (C120z & C128z)).
    subst ms4. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP4 as (DE4 & LK4 & LS4 & BK4).
    assert (DT4 : DState.d_t d4 = DState.d_t d) by (rewrite DE4; exact DT3).
    assert (DA4 : DState.d_alloc_n d4 = DState.d_alloc_n d) by (rewrite DE4; exact DA3).
    assert (DS4 : DState.d_sched32 d4 = DState.d_sched32 d) by (rewrite DE4; exact DS3).
    assert (DC4 : DState.d_cfg d4 = DState.d_cfg d) by (rewrite DE4; exact DC3).
    assert (GEX : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a ->
              (p + 120 <= a < p + 124) \/ (p + 128 <= a < p + 136)
              \/ (exists km, In km LBL /\ blk_addr km <= a < blk_addr km + blk_size km
                             /\ (blk_addr km + blk_size km <= p \/ p + 248 <= blk_addr km))).
    { intros a [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [left; exact H| right; left; exact H|].
      subst b'. right; right. unfold gz_msg_freed in EF. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate|]. injection EF as Eb. subst bm.
      destruct (MSGF3 b sm eq_refl) as (km & Lkm & Ikm & BKm3 & OWNm & _).
      rewrite BKm3 in Lk. injection Lk as <-. exists km. split; [exact Ikm|]. split; [exact Hk|].
      exact (AP b km OWNm Lkm). }
    assert (GEXF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a ->
              GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a).
    { intros a [H|[H|(b & EF & (b' & k & [Eb|[]] & Lk & Hk))]]; [left; lia| left; lia|].
      subst b'. right. unfold gz_msg_freed in EF. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [discriminate|].
      destruct (gz_err g =? Z_MEM_ERROR) eqn:EME; [discriminate|]. injection EF as Eb. subst bm.
      destruct (MSGF3 b sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
      rewrite BKm3 in Lk. injection Lk as <-. exists b, km. split; [exact BM_IN|].
      split; [| split; [exact Lkm| exact Hk]].
      intros E. apply S_NM. unfold GzCloseCalleeS.msg_frees, gz_msg_freed. rewrite EMSG, EME. left. exact E. }
    rewrite SPM in CP4.
    assert (FR5 : rw_cells psegsUS m5 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 USP); [| exact FR4]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & _)]]; [lia| lia|]. destruct (BLW km Ikm). lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK5 : stk psegsUS m5 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m5 _ _ FR5) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV3 XB3
                  (tls_ok _ _ _ _ _ HRH HTP XB3) DS3 DC3 DA3 CP4 STK5) as INV4.
    assert (CFD5 : rw_cells psegsUS m5 (p + 28) [C4 (Z_to_bv 64 (gz_fd g))]).
    { apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 RH4 HTP); [| exact CFD4]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [apply SELFIN3; lia|]. intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & HA)]]; lia. }
    assert (CPA5 : rw_cells psegsUS m5 (p + 32) [C8 (Z_to_bv 64 pa)]).
    { apply (keep_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP4 RH4 HTP); [| exact CPA4]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [apply SELFIN3; lia|]. intros Hx. destruct (GEX a Hx) as [H|[H|(km & Ikm & Hk & HA)]]; lia. }
    assert (XB4 : forall a, (X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB3 a H)|]. destruct (GEX a H) as [H1|[H1|(km & Ikm & Hk & _)]].
      - apply SELFIN. lia.
      - apply SELFIN. lia.
      - exists km. split; [apply in_or_app; right; exact Ikm| exact Hk]. }
    assert (XF4 : forall a, (X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [H|H]; [exact (XF3 a H)| left; exact (GEXF a H)]. }
    assert (LC4 : forall k, In k LBL -> In k LBL4 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d3 LBL LBL3 LBL4 (GzCloseCalleeS.msg_frees g) _ _ LS4 _ LC3).
      intros b k Hb Lb. unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb|]. destruct Hb as [<-|[]].
      destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN). rewrite BKm3 in Lb. injection Lb as <-.
      split; [exact BM_IN| exact Lkm]. }
    pose proof CP4 as CP4'. destruct CP4' as ((_ & STKc4 & _) & _). rewrite USP in STKc4.
    assert (BKp4 : bmapS (DState.d_blocks d4) LBL4 (gz_path_blk g) = Some kp) by exact (BK4 _ kp P_NM BKp3).
    assert (Ikp4 : In kp LBL4).
    { apply (LS4 kp Ikp3). intros b' Hb' Lb'. apply P_NM.
      assert (E' : b' = gz_path_blk g).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb'. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb'|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb'|]. destruct Hb' as [<-|[]].
        destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
        rewrite BKm3 in Lb'. injection Lb' as <-. exact (HINJ bm _ km km BM_IN PATH_IN Lkm Lkp eq_refl). }
      rewrite E' in Hb'. exact Hb'. }
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzw_k4. cbv beta.
    eapply GzCloseRWalkU.zseq_cps with (l2 := [ZHooksD.ZF (gz_self g)]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT4.
      exact (runw_k5 _ _ _ _ _ l g ret1 r e' sy' SC). }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL4) (lo := lo) (B := B) (b := gz_path_blk g) (k := kp).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK4, (GzCloseRWalkU.existsb_notin _ _ P_NM). exact LKp3.
          * exists kp. split; [exact BKp4| exact Ikp4].
      - exact BKp4.
      - rewrite unsigned_lit by lia. symmetry. exact Akp.
      - rewrite SPM.
        eapply (pre_k0 FREE_STACK_SU 0 TB m st d LB LBL ra _ sp tp fc lo B _ st4 d4 m5 LBL4 fc4);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact CP| exact INV4| exact XB4|
           exact DS4| exact DC4| exact DA4| exact STKc4| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u5 d5] st5 ms5 (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                           & F5 & fc5 & m6 & LBL5 & E5 & CP5 & FP5 & _).
    subst ms5. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP5 as (DE5 & LK5 & LS5 & BK5).
    assert (DT5 : DState.d_t d5 = DState.d_t d) by (rewrite DE5; exact DT4).
    assert (DA5 : DState.d_alloc_n d5 = DState.d_alloc_n d) by (rewrite DE5; exact DA4).
    assert (DS5 : DState.d_sched32 d5 = DState.d_sched32 d) by (rewrite DE5; exact DS4).
    assert (DC5 : DState.d_cfg d5 = DState.d_cfg d) by (rewrite DE5; exact DC4).
    assert (OWNp : forall x, In x [gz_path_blk g] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_path g)).
    rewrite SPM in CP5.
    assert (FR6 : rw_cells psegsUS m6 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP5 USP); [| exact FR5]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (GzCloseRWalkU.fp_single _ _ _ _ a Lkp BKp4) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lkp in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK6 : stk psegsUS m6 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m6 _ _ FR6) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV4 XB4
                  (tls_ok _ _ _ _ _ HRH HTP XB4) DS4 DC4 DA4 CP5 STK6) as INV5.
    pose proof CP4 as CP4''. destruct CP4'' as ((_ & _ & _ & RH5 & _) & _).
    assert (IkS4 : In kS LBL4).
    { apply (LS4 kS IkS3). intros b' Hb' Lb'. apply S_NM.
      assert (E' : b' = gz_self g).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed in Hb'. destruct (gz_msg g) as [|bm sm] eqn:EMSG; [destruct Hb'|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hb'|]. destruct Hb' as [<-|[]].
        destruct (MSGF3 bm sm eq_refl) as (km & Lkm & _ & BKm3 & _ & BM_IN).
        rewrite BKm3 in Lb'. injection Lb' as <-. exact (HINJ bm _ km km BM_IN SELF_IN Lkm LkS eq_refl). }
      rewrite E' in Hb'. exact Hb'. }
    assert (SELFIN4 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL4) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS4| lia]. }
    kb_keep1 CP5 RH5 HTP CFD5 CFD6 m6 SELFIN4 AP Lkp BKp4 OWNp.
    assert (XB5 : forall a, ((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB4 a H)|]. apply (GzCloseRWalkU.fp_single _ _ _ _ a Lkp BKp4) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lkp in Lk. injection Lk as <-.
      exists kp. split; [apply in_or_app; right; exact Ikp| exact Hk]. }
    assert (XF5 : forall a, ((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [H|H]; [exact (XF4 a H)|]. apply (GzCloseRWalkU.fp_single _ _ _ _ a Lkp BKp4) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). left. right. exists (gz_path_blk g), k.
      split; [exact PATH_IN|]. split; [intros E; exact (SNEP (eq_sym E))|]. split; [exact Lk| exact Hk]. }
    assert (LC5 : forall k, In k LBL -> In k LBL5 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d4 LBL LBL4 LBL5 [gz_path_blk g] _ _ LS5 _ LC4).
      intros b k [<-|[]] Lb. rewrite BKp4 in Lb. injection Lb as <-. split; [exact PATH_IN| exact Lkp]. }
    pose proof CP5 as CP5'. destruct CP5' as ((_ & STKc5 & _) & _). rewrite USP in STKc5.
     
    to_evtU. zstep. rewrite (sx32_small (gz_fd g) ltac:(lia)). zstep. apply evt_done.
    unfold gzw_k5. cbv beta.
    assert (RUNC : ZHooksS.gh_close HK0 (gz_fd g) (ZHooksS.gs0 d5)
                   = Prog.MRet (r, ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])).
    { cbn [ZHooksS.gh_close ZHooksS.hooksS]. unfold ZHooksS.sys_step, ZHooksS.gs0.
      cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_log]. rewrite DT5, SC. reflexivity. }
    eapply GzCloseRWalkU.zseq_cps with (l2 := [ZHooksD.ZF (gz_self g)]).
    { exact RUNC. }
    { intros l. exact (runw_k7 _ _ _ _ _ l g ret1 r). }
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS Z ZHooksD.G0
                    (fun hk => ZHooksS.gh_close hk (gz_fd g)) d5 r _ st5 _ _ RUNC)).
    cbn [ZHooksS.gs_log rev ZHooksD.replayD].
    match goal with |- implM _ _ _ ?Q ?ms =>
      change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit
                (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' [])))
                (fun _ => DslMonad.retD r) d5) st5 Q ms) end.
    apply ZcLift.implMD_modify_l.
    assert (CPC : cpre 16 0 m6 st5 d5 LB LBL5 ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc5 lo B).
    { pose proof CP as CPq. destruct CPq as (_ & (_ & _ & HRA & _)).
      eapply (pre_k0 16 0 TB m st d LB LBL ra ra sp tp fc lo B _ st5 d5 m6 LBL5 fc5);
        [lia| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact CP| exact INV5| exact XB5|
         exact DS5| exact DC5| exact DA5| exact STKc5| exact HRA]. }
    pose proof CPC as CPC'. destruct CPC' as ((_ & _ & _ & _ & _ & SYSP & ERRP & _) & _).
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d5))))
                (gz_fd g)) as [[rM eM] sM] eqn:SCM.
    assert (SC5 : SysState.sys_close (DslZlibS.zt_sys (DState.d_t d5)) (DslZlibS.zt_errno (DState.d_t d5)) (gz_fd g) = (r, e', sy'))
      by (rewrite DT5; exact SC).
    destruct (GzCloseRWalkU.sys_close_e _ _ _ _ _ _ _ _ _ _ SCM SC5) as (ER & ES & EX). subst rM sM.
    eapply evt_mono.
    { eapply (GzCloseRWalkU.close_evt HCLOSE); [rewrite SPM; exact SYSP| rewrite SPM; exact ERRP| reflexivity| lia| exact SCM]. }
     
    intros ms7 (t0f & t1f & t2f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & m7
                & E7 & MU7 & WM7 & MI7 & ST7 & (SC7 & EC7)).
    subst ms7. cbn [ITree.epost fst snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    set (d6 := ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d5) (DState.d_sched32 d5) (DState.d_cfg d5) sy' e' []) d5) in *.
    assert (DB6 : DState.d_blocks d6 = DState.d_blocks d5) by reflexivity.
    assert (DS6 : DState.d_sched32 d6 = DState.d_sched32 d) by exact DS5.
    assert (DA6 : DState.d_alloc_n d6 = DState.d_alloc_n d) by exact DA5.
    assert (DC6 : DState.d_cfg d6 = DState.d_cfg d) by exact DC5.
    assert (D6S : DslZlibS.zt_sys (DState.d_t d6) = sy') by reflexivity.
    assert (D6E : DslZlibS.zt_errno (DState.d_t d6) = e') by reflexivity.
    assert (EC7' : rw_cells psegsUS m7 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d6)))]).
    { rewrite D6E. destruct EX as [<-|(E1 & E2)]; [exact EC7|]. rewrite E1, Z_to_bv_bv_unsigned in EC7.
      rewrite E2. exact EC7. }
    rewrite SPM in MU7, ST7.
    pose proof (tsys_cpost m6 m7 st5 d5 d6 LB LBL5 ra (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc5 lo B CPC MU7 WM7 MI7 ST7
                  ltac:(rewrite D6S; exact SC7) EC7' DB6 eq_refl eq_refl eq_refl) as CPclose.
    assert (FR7 : rw_cells psegsUS m7 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPclose USP); [| exact FR6]. intros a Hza. cbn [cells_size csize] in Hza.
      split; [tauto| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia))]. }
    assert (STK7 : stk psegsUS m7 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m7 _ _ FR7) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV5 XB5
                  (tls_ok _ _ _ _ _ HRH HTP XB5) DS5 DC5 DA5 CPclose STK7) as INV6.
    assert (XB6 : forall a, (((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                              \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a) \/ False)
                            -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|[]]. exact (XB5 a H). }
    pose proof CPclose as CPc'. destruct CPc' as ((_ & STKc6 & _) & _). rewrite USP in STKc6.
    assert (S_NP : ~ In (gz_self g) [gz_path_blk g]) by (intros [E|[]]; exact (SNEP (eq_sym E))).
    assert (BKS5 : bmapS (DState.d_blocks d6) LBL5 (gz_self g) = Some kS) by exact (BK5 _ kS S_NP (BK4 _ kS S_NM BKS3)).
    assert (IkS5 : In kS LBL5).
    { apply (LS5 kS IkS4). intros b' [<-|[]] Lb'. rewrite BKp4 in Lb'. injection Lb' as E.
      apply S_NP. left. exact (HINJ _ _ kp kS PATH_IN SELF_IN Lkp LkS (f_equal blk_id E)). }
     
    to_evtU. zstep. zstep. zstep.
    rewrite (alu_w r ret1 (GzCloseRWalkU.sys_close_r _ _ _ _ _ _ SC)).
    zstep. zstep. apply evt_done.
    unfold gzw_k7. cbv beta.
    eapply GzCloseRWalkU.zseq_cps with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL5) (lo := lo) (B := B) (b := gz_self g) (k := kS).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite DB6, LK5, (GzCloseRWalkU.existsb_notin _ _ S_NP), LK4, (GzCloseRWalkU.existsb_notin _ _ S_NM). exact LKS3.
          * exists kS. split; [exact BKS5| exact IkS5].
      - exact BKS5.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite SPM.
        eapply (pre_k0 FREE_STACK_SU 0 TB m st d LB LBL ra _ sp tp fc lo B _ st5 d6 m7 LBL5 fc5);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact CP| exact INV6| exact XB6|
           exact DS6| exact DC6| exact DA6| exact STKc6| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u7 d7] st7 ms8 (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g
                           & F7 & fc7 & m8 & LBL7 & E8 & CP7 & FP7 & _).
    subst ms8. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP7 as (DE7 & LK7 & LS7 & BK7).
    rewrite SPM in CP7.
    assert (FR8 : rw_cells psegsUS m8 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP7 USP); [| exact FR7]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (GzCloseRWalkU.fp_single _ _ _ _ a LkS BKS5) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite LkS in Lk. injection Lk as <-. destruct (BLW kS IkS). lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK8 : stk psegsUS m8 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m8 _ _ FR8) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV6 XB6
                  (tls_ok _ _ _ _ _ HRH HTP XB6) DS6 DC6 DA6 CP7 STK8) as INV7.
    assert (XF7 : forall a, ((((X3 a \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d3) LBL3) p g a)
                               \/ gz_blks_fp (bmapS (DState.d_blocks d4) LBL4) [gz_path_blk g] a) \/ False)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d6) LBL5) [gz_self g] a)
                            -> GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a
                               \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [[H|[]]|H]; [exact (XF5 a H)|]. apply (GzCloseRWalkU.fp_single _ _ _ _ a LkS BKS5) in H. right. exact H. }
    pose proof (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV7 XF7) as INV7w.
    assert (LC7 : forall k, In k LBL -> In k LBL7 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d6 LBL LBL5 LBL7 [gz_self g] _ _ LS7 _ LC5).
      intros b k [<-|[]] Lb. rewrite BKS5 in Lb. injection Lb as <-. split; [exact SELF_IN| exact LkS]. }
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in FR8 by lia.
     
    to_evtU. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS Z ZHooksD.G0 (gzw_res r ret1) d7 st7 _ _)).
    apply evt_done.
    unfold GzCloseS.gzclose_post_s. cbv beta iota.
    exists t0g, t1g, t2g, a1g, a2g, a3g, a4g, a5g, a6g, a7g, t3g, t4g, t5g, t6g, F7, fc7, m8, LBL7.
    split; [reflexivity|]. split; [exact INV7w| exact LC7].
  Qed.

  

  Lemma gzw_tail1 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B TB ret1 : Z)
      (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word) (jk : list byte),
    0 < p -> p mod 8 = 0 -> - 2 ^ 31 <= ret1 < 2 ^ 31 -> Tg <= TB ->
    cpre GzCloseS.GZCLOSE_STACK_S TB m st d LB LBL ra sp tp fc lo B ->
    GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    rw_cells psegsUS m (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
    stk psegsUS m lo (bv_unsigned sp - 32) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzw_tail_m g ret1 hk) d) st
      (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
         ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
      (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 ret1) a03 a13 a23 a33 a43
               a53 a63 a73 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
          F3 (Z_to_bv 64 (AddrUS.f_gzclose_w + 104)) fc None m (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B TB ret1
      ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 jk Hp Hal R1R HTB CP WH FR STK32.
    let x := eval vm_compute in (AddrUS.f_gzclose_w + 104) in change (AddrUS.f_gzclose_w + 104) with x.
    destruct WH as (MW & HR & HHV & (WW & WC) & HIN).
    destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & REST & BSELF & RG & AP & BF).
    destruct (gzrep_wfieldsU _ _ _ _ _ _ HR) as (CDI & CSK).
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32 in RG'.
    destruct RG' as (_ & _ & _ & (FD0 & FD1) & (SZ0 & SZ1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER0 & ER1) & _).
    pose proof WW as (Hwok & Hwx). pose proof Hwok as (_ & _ & _ & Hd & _ & _ & _ & _ & H0 & H1).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof CP as CPx. destruct CPx as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & (HTP & SP16 & HRA & _)).
    assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
    assert (SPM : bv_unsigned sp + -32 = bv_unsigned sp - 32) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
      replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact SP16. }
    pose proof HIN as (NDB & HINB & HINJ).
    assert (HINB' : forall b, In b (gz_blks g) -> exists k, bmapS (DState.d_blocks d) LBL b = Some k /\ In k LBL) by exact HINB.
    assert (BLW : forall k, In k LBL -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
    { intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Hk))) as (B0 & _ & B1).
      split; lia. }
    destruct BSELF as (kS & LkS & AkS & SkS).
    destruct (HINB' (gz_self g) (or_introl eq_refl)) as (kS' & LkS' & IkS). unfold GzCloseS.gzc_L in LkS.
    rewrite LkS in LkS'. injection LkS' as <-.
    assert (SB : p + 248 <= ATOP) by (destruct (BLW kS IkS); lia).
    assert (SELFIN : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS| lia]. }
    pose proof REST as (PATHB & PATHC & MSGOK & BUFOK & SOK).
    destruct PATHB as (kp & Lkp & Akp & Skp). unfold GzCloseS.gzc_L in Lkp.
    assert (PATH_IN : In (gz_path_blk g) (gz_blks g)) by (right; left; reflexivity).
    assert (SELF_IN : In (gz_self g) (gz_blks g)) by (left; reflexivity).
    destruct (HINB' _ PATH_IN) as (kp' & Lkp' & Ikp). rewrite Lkp in Lkp'. injection Lkp' as <-.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP MUN WM MI ST) as INV0.
    destruct (SysState.sys_close (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g))
      as [[r e'] sy'] eqn:SC.
    assert (SNEP : gz_self g <> gz_path_blk g).
    { intros E. pose proof NDB as ND. unfold gz_blks in ND. apply (nodup_cons_notin _ _ ND). left. exact (eq_sym E). }
     
    to_evtU. zstep.
    destruct (Z.eqb_spec (gz_size g) 0) as [SZE | SZN].
    {  
      rewrite SZE, (sx32_small 0 ltac:(lia)). zstep.
      match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsz end;
        [| exfalso; unfold bv_eqb in Bsz; apply Z.eqb_neq in Bsz; apply Bsz; reflexivity].
      apply evt_done.
      apply (GzCloseRWalkU.zliftS_run_eq _ (fun hk => gzw_k3 g ret1 hk)).
      { exact (runw_prog0 _ _ _ _ _ _ g ret1 r e' sy' SC SZE). }
      assert (GBF : gz_bufs g = false) by (unfold gz_bufs; rewrite SZE; reflexivity).
      destruct (BF GBF) as (EIN0 & EOUT0).
      assert (NDL0 : NoDup ([gz_self g; gz_path_blk g] ++ GzCloseRWalkU.msg_blks g ++ gz_strm_blks (gz_strm g))).
      { pose proof NDB as ND. unfold gz_blks in ND. rewrite EIN0, EOUT0 in ND. exact ND. }
      assert (SELF_NX0 : ~ In (gz_self g) ([gz_path_blk g] ++ GzCloseRWalkU.msg_blks g ++ gz_strm_blks (gz_strm g)))
        by exact (GzCloseRWalkU.nodup_cons_notin _ _ NDL0).
      assert (PATH_NX0 : ~ In (gz_path_blk g) (GzCloseRWalkU.msg_blks g ++ gz_strm_blks (gz_strm g)))
        by exact (GzCloseRWalkU.nodup_cons_notin _ _ (GzCloseRWalkU.nodup_app_r [gz_self g] _ NDL0)).
      assert (P_NM : ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply PATH_NX0. apply in_or_app; left.
        unfold GzCloseRWalkU.msg_blks. destruct (gz_msg g); [destruct Hi|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (S_NM : ~ In (gz_self g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply SELF_NX0. apply in_or_app; right.
        apply in_or_app; left. unfold GzCloseRWalkU.msg_blks. destruct (gz_msg g); [destruct Hi|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (MSGF3 : forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km
                 /\ In km LBL /\ bmapS (DState.d_blocks d) LBL bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
      { intros bm sm EM. assert (OWN : In bm (gz_owned g)) by exact (in_owned_msg g bm sm EM).
        assert (BM_IN : In bm (gz_blks g)) by (unfold gz_owned in OWN; destruct (gz_blks g); [destruct OWN| right; exact OWN]).
        destruct (HINB' bm BM_IN) as (km & Lkm & Ikm). exists km.
        split; [exact Lkm|]. split; [exact Ikm|]. split; [exact Lkm|]. split; [exact OWN| exact BM_IN]. }
      assert (MFL : GzCloseCalleeS.ids_listed bmapS d LBL (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
        destruct (gz_msg g) as [|bm sm] eqn:EMSG; [split; [constructor| intros b []]|].
        destruct (gz_err g =? Z_MEM_ERROR); [split; [constructor| intros b []]|].
        split; [constructor; [intros Hn; inversion Hn| constructor]|].
        intros b [<-|[]]. destruct (MSGF3 bm sm eq_refl) as (km & Lkm & Ikm & _ & _ & _).
        split; [exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkm)| exists km; split; [exact Lkm| exact Ikm]]. }
      exact (gzw_tail2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B TB
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m st d LBL (fun _ => False) kS kp pa ma ret1 r e' sy' jk
                eq_refl Hp Hal ltac:(lia) ltac:(lia) R1R HTB CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV0
                (fun a H => False_ind _ H) (fun a H => False_ind _ H) (fun k Hk => or_introl Hk)
                eq_refl eq_refl eq_refl eq_refl FR STK32 CFD CPA C120 C128 MSGOK MFL MSGF3 Lkp Ikp
                (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkp) LkS IkS (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS) P_NM S_NM SNEP). }
     
    assert (SXV : exists v, sx32 (Z_to_bv 64 (gz_size g)) = Z_to_bv 64 v /\ 0 < v < 2^64).
    { destruct (Z_lt_dec (gz_size g) (2^31)).
      - exists (gz_size g). split; [apply sx32_small; lia| lia].
      - exists (gz_size g - 2^32 + 2^64). split; [| lia].
        rewrite sx32_big by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
        change (2 ^ Z.of_N 64) with (2^64). rewrite <- (Z.mod_add (gz_size g - 2^32) 1 (2^64)) by lia. f_equal; lia. }
    destruct SXV as (v & SXE & SXR). rewrite SXE.
    zstep.
    match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:Bsz end.
    { exfalso. unfold bv_eqb in Bsz. apply Z.eqb_eq in Bsz. rewrite !unsigned_lit in Bsz by lia. lia. }
    destruct (H1 SZN) as (_ & (bi & si & EIN & _) & _ & Hd1 & Hd0).
    assert (GB : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZN).
    destruct (BUFOK GB) as (BIN & BOUT). rewrite EIN in BIN.
    destruct BIN as ((ki & Lki & Aki & Ski) & _).
    assert (BI_IN : In bi (gz_blks g)).
    { unfold gz_blks. rewrite EIN. apply in_or_app; right. apply in_or_app; left. left. reflexivity. }
    destruct (HINB' bi BI_IN) as (ki' & Lki' & Iki). unfold GzCloseS.gzc_L in Lki. rewrite Lki in Lki'. injection Lki' as <-.
    destruct (BLW ki Iki) as (BI0 & BI1).
    pose proof INV0 as INV0'. destruct INV0' as ((_ & _ & _ & RH1 & _) & _).
     
    zstep. rewrite (sx32_small (gz_direct g) ltac:(destruct Hd; lia)). zstep.
    destruct Hd as [D0 | D1].
    2:{  
      rewrite D1. br_t Bd.
      destruct (Hd1 D1) as (EOUT & EST).
      assert (NDL : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ msg_blks g)).
      { pose proof NDB as ND. unfold gz_blks in ND. rewrite EIN, EOUT, EST in ND. cbn [gz_strm_blks] in ND.
        rewrite app_nil_r in ND. exact ND. }
      assert (SELF_NX : ~ In (gz_self g) ([gz_path_blk g] ++ [bi] ++ msg_blks g)) by exact (nodup_cons_notin _ _ NDL).
      assert (OWNi : forall x, In x [bi] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_in g bi si EIN)).
      rewrite <- SPM in FR.
       
      zstep. zstep. apply evt_done.
      apply (zliftS_run_eq _ (gzw_k2 g bi ret1)).
      { exact (runw_prog_d1 _ _ _ _ _ _ g ret1 r e' sy' SC bi si SZN ltac:(lia) EIN). }
      unfold gzw_k2. cbv beta.
      eapply zseq_cps with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g).
      { reflexivity. }
      { intros l. exact (runw_k3 _ _ _ _ _ l g ret1 r e' sy' SC). }
      eapply implM_mono.
      { eapply HFREE with (LB := LB) (LBL := LBL) (lo := lo) (B := B) (b := bi) (k := ki).
        - unfold GzCloseCalleeS.ids_listed. split.
          + constructor; [intros Hn; inversion Hn| constructor].
          + intros b [<-|[]]. split; [exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lki)| exists ki; split; [exact Lki| exact Iki]].
        - exact Lki.
        - rewrite unsigned_lit by lia. symmetry. exact Aki.
        - rewrite SPM.
          eapply (pre_k0 FREE_STACK_SU 0 TB m st d LB LBL ra _ sp tp fc lo B _ st d m LBL fc);
            [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact CP| exact INV0| intros a []|
             reflexivity| reflexivity| reflexivity| exact STK32| rewrite unsigned_lit by lia; reflexivity]. }
       
      intros [u3 d3] st3 ms3 (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c
                             & F4 & fc3 & m4 & LBL3 & E3 & CP3 & FP3 & _).
      subst ms3. cbn [snd].
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      destruct FP3 as (DE3 & LK3 & LS3 & BK3).
      assert (DT3 : DState.d_t d3 = DState.d_t d) by (rewrite DE3; reflexivity).
      assert (DA3 : DState.d_alloc_n d3 = DState.d_alloc_n d) by (rewrite DE3; reflexivity).
      assert (DS3 : DState.d_sched32 d3 = DState.d_sched32 d) by (rewrite DE3; reflexivity).
      assert (DC3 : DState.d_cfg d3 = DState.d_cfg d) by (rewrite DE3; reflexivity).
      rewrite SPM in CP3, FR.
      assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP3 USP); [| exact FR]. intros a Hza. cbn [cells_size csize] in Hza. split.
        - intros Hx. apply (fp_single _ _ _ _ a Lki Lki) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
          rewrite Lki in Lk. injection Lk as <-. lia.
        - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
      assert (STK4 : stk psegsUS m4 (bv_unsigned sp - 32) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
      pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV0 (fun a H => False_ind _ H)
                    (fun i _ H => H) eq_refl eq_refl eq_refl CP3 STK4) as INV3.
      assert (IkS3 : In kS LBL3).
      { apply (LS3 kS IkS). intros b' [<-|[]] Lb'. rewrite Lki in Lb'. injection Lb' as Eki.
        apply SELF_NX. assert (E' : bi = gz_self g) by exact (HINJ bi (gz_self g) ki kS BI_IN SELF_IN Lki LkS (f_equal blk_id Eki)).
        rewrite <- E'. apply in_or_app; right. left. reflexivity. }
      assert (SELFIN3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL3) a).
      { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS3| lia]. }
      kb_keep1 CP3 RH1 HTP CFD CFD4 m4 SELFIN AP Lki Lki OWNi.
      kb_keep1 CP3 RH1 HTP CPA CPA4 m4 SELFIN AP Lki Lki OWNi.
      kb_keep1 CP3 RH1 HTP C120 C1204 m4 SELFIN AP Lki Lki OWNi.
      kb_keep1 CP3 RH1 HTP C128 C1284 m4 SELFIN AP Lki Lki OWNi.
      assert (XB3 : forall a, (False \/ gz_blks_fp (bmapS (DState.d_blocks d) LBL) [bi] a) -> GzCallP.gz_in_blks (LB ++ LBL) a).
      { intros a [[]|H]. apply (fp_single _ _ _ _ a Lki Lki) in H.
        destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lki in Lk. injection Lk as <-.
        exists ki. split; [apply in_or_app; right; exact Iki| lia]. }
      pose proof CP3 as CP3'. destruct CP3' as ((_ & STKc3 & _) & _). rewrite USP in STKc3.
      assert (MSGF : forall bm sm, gz_msg g = GzMsg bm sm -> exists km,
                 bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL /\ In km LBL3
                 /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ ZHooksD.blk_lookup bm (DState.d_blocks d3) <> None
                 /\ ~ In bm [bi] /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
      { intros bm sm EMSG.
        assert (NDL' : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ [bm]))
          by (pose proof NDL as ND; unfold msg_blks in ND; rewrite EMSG in ND; exact ND).
        assert (BM_IN : In bm (gz_blks g)).
        { unfold gz_blks. rewrite EIN, EOUT, EMSG. do 3 (apply in_or_app; right). apply in_or_app; left. left. reflexivity. }
        assert (BI_NM : ~ In bm [bi]).
        { pose proof NDL' as ND. apply nodup_app_r in ND. intros [E|[]].
          apply (nodup_app_disj [bi] _ bi ND (or_introl eq_refl)). left. exact (eq_sym E). }
        destruct (HINB' bm BM_IN) as (km & Lkm & Ikm).
        exists km. split; [exact Lkm|]. split; [exact Ikm|].
        assert (Ikm3 : In km LBL3).
        { apply (LS3 km Ikm). intros b' [<-|[]] Lb'. rewrite Lki in Lb'. injection Lb' as E.
          apply BI_NM. left. exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (f_equal blk_id E)). }
        split; [exact Ikm3|]. split; [exact (BK3 bm km BI_NM Lkm)|].
        split; [rewrite LK3, (existsb_notin _ _ BI_NM); exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkm)|].
        split; [exact BI_NM|]. split; [exact (in_owned_msg g bm sm EMSG)| exact BM_IN]. }
      assert (MSG4 : msg_ok psegsUS m4 (bmapS (DState.d_blocks d3) LBL3) g ma).
      { pose proof MSGOK as M0. unfold msg_ok in M0 |- *.
        destruct (gz_msg g) as [|bm sm] eqn:EMSG; [exact M0|].
        destruct M0 as (HE & (km0 & Lkm0 & Akm & Skm) & CM). unfold GzCloseS.gzc_L in Lkm0.
        destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm3 & BKm3 & _ & BI_NM & OWNm & BM_IN).
        rewrite Lkm in Lkm0. injection Lkm0 as <-. destruct (BLW km Ikm) as (BM0 & BM1).
        split; [exact HE|]. split; [exists km; split; [exact BKm3| split; [exact Akm| exact Skm]]|].
        apply (keep_blk st LB LBL _ tp _ lo m st3 d3 m4 LBL3 fc3 B ma _ CP3 RH1 HTP) in CM;
          [exact CM| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm| lia]|];
             intros Hx; apply (fp_single _ _ _ _ a Lki Lki) in Hx; destruct Hx as (b' & k' & [<-|[]] & Lk' & Hk');
             rewrite Lki in Lk'; injection Lk' as <-;
             refine (GzCloseRWalkU.blk_disj RHEAP GZ_RHEAP_DISJ st (LB ++ LBL) m km ki HRH (in_or_app _ _ _ (or_intror Ikm))
                       (in_or_app _ _ _ (or_intror Iki)) _ a ltac:(lia) Hk'); intros E; apply BI_NM; left;
             exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (eq_sym E))]. }
      assert (MFL : GzCloseCalleeS.ids_listed bmapS d3 LBL3 (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
        destruct (gz_msg g) as [|bm sm] eqn:EMSG.
        - split; [constructor| intros b []].
        - destruct (gz_err g =? Z_MEM_ERROR).
          + split; [constructor| intros b []].
          + destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm3 & BKm3 & LKm3 & _).
            split; [constructor; [intros Hn; inversion Hn| constructor]|].
            intros b [<-|[]]. split; [exact LKm3| exists km; split; [exact BKm3| exact Ikm3]]. }
      assert (PATH_NX : ~ In (gz_path_blk g) ([bi] ++ msg_blks g)).
      { pose proof (nodup_app_r [gz_self g] _ NDL) as ND. exact (nodup_cons_notin _ _ ND). }
      assert (P_NIi : ~ In (gz_path_blk g) [bi]) by (intros Hi; apply PATH_NX; apply in_or_app; left; exact Hi).
      assert (P_NM : ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply PATH_NX. apply in_or_app; right.
        unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (BKp3 : bmapS (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp) by exact (BK3 _ kp P_NIi Lkp).
      assert (Ikp3 : In kp LBL3).
      { apply (LS3 kp Ikp). intros b' [<-|[]] Lb'. rewrite Lki in Lb'. injection Lb' as E.
        apply P_NIi. left. exact (HINJ bi _ ki kp BI_IN PATH_IN Lki Lkp (f_equal blk_id E)). }
      assert (LKp3 : ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d3) <> None).
      { rewrite LK3, (existsb_notin _ _ P_NIi). exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkp). }
      assert (S_NIi : ~ In (gz_self g) [bi]) by (intros Hi; apply SELF_NX; apply in_or_app; right; apply in_or_app; left; exact Hi).
      assert (S_NM : ~ In (gz_self g) (GzCloseCalleeS.msg_frees g)).
      { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply SELF_NX. do 2 (apply in_or_app; right).
        unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
        destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
      assert (BKS3 : bmapS (DState.d_blocks d3) LBL3 (gz_self g) = Some kS) by exact (BK3 _ kS S_NIi LkS).
      assert (LKS3 : ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d3) <> None).
      { rewrite LK3, (existsb_notin _ _ S_NIi). exact (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS). }
      assert (MSGF3 : forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL
                 /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
      { intros bm sm EM. destruct (MSGF bm sm EM) as (km & Lkm & Ikm & _ & BKm3 & _ & _ & OWNm & BM_IN).
        exists km. split; [exact Lkm|]. split; [exact Ikm|]. split; [exact BKm3|]. split; [exact OWNm| exact BM_IN]. }
      assert (XF3 : forall a, (False \/ gz_blks_fp (bmapS (DState.d_blocks d) LBL) [bi] a) ->
                GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
      { intros a [[]|H]. apply (fp_single _ _ _ _ a Lki Lki) in H. destruct H as (b & k & [<-|[]] & Lk & Hk).
        left. right. exists bi, k. split; [exact BI_IN|]. split; [intros E; apply S_NIi; left; exact E|].
        split; [exact Lk| exact Hk]. }
      assert (LC3 : forall k, In k LBL -> In k LBL3 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
      { refine (lc_step d LBL LBL LBL3 [bi] _ _ LS3 _ (fun k Hk => or_introl Hk)).
        intros b k [<-|[]] Lb. rewrite Lki in Lb. injection Lb as <-. split; [exact BI_IN| exact Lki]. }
      exact (gzw_tail2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B TB
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4 st3 d3 LBL3 _ kS kp pa ma ret1 r e' sy' jk
                eq_refl Hp Hal ltac:(lia) ltac:(lia) R1R HTB CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV3 XB3 XF3 LC3
                DT3 DA3 DS3 DC3 FR4 STKc3 CFD4 CPA4 C1204 C1284 MSG4 MFL MSGF3 BKp3 Ikp3 LKp3 BKS3 IkS3 LKS3 P_NM S_NM SNEP). }
     
    rewrite D0. br_f Bd.
    pose proof HB as (_ & _ & _ & _ & _ & HTg0 & _).
    destruct (Hd0 D0) as (bo & oo & z & ds & q & EOUT & _ & _ & EST & _).
    pose proof Hwx as (_ & XB & _). pose proof (XB z ds EST) as CK.
    assert (ISC : Deflate.deflateStateCheck ds = false) by (first [exact CK | exact (proj1 CK)]).
    zstep. zstep. apply evt_done.
    apply (zliftS_run_eq _ (gzw_prog g z ds bo bi ret1)).
    { exact (runw_prog_eq _ _ _ _ _ _ g ret1 r e' sy' SC z ds bi si bo oo SZN D0 EST ISC EIN EOUT). }
    unfold gzw_prog.
    eapply zseq_cps with
      (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi; ZHooksD.ZF bo]).
    { exact (run_dend _ _ _ _ _ [] z ds ISC). }
    { intros l. exact (runw_k1 _ _ _ _ _ l g ret1 r e' sy' SC bo bi). }
    assert (DEF_IN : forall b, In b (gz_def_blks ds) -> In b (gz_blks g)).
    { intros b Hb. unfold gz_blks. rewrite EST. cbn [gz_strm_blks].
      apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hb. }
    unfold gz_strm_ok in SOK. rewrite EST in SOK.
    eapply implM_mono.
    { eapply HDEND with (LB := LB) (LBL := LBL) (lo := lo) (B := B).
      - rewrite unsigned_lit by lia. reflexivity.
      - exact (proj1 SOK).
      - exact ISC.
      - unfold GzCloseCalleeS.ids_listed. split.
        + pose proof NDB as ND. unfold gz_blks in ND. rewrite EST in ND. cbn [gz_strm_blks] in ND.
          do 4 apply nodup_app_r in ND. exact ND.
        + intros b Hb. destruct (HINB' b (DEF_IN b Hb)) as (k & Lk & Ik).
          split; [exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lk)| exists k; split; [exact Lk| exact Ik]].
      - exists kS. split; [exact IkS|]. split; [lia|]. split; [lia|].
        intros b' Hb' Lb'.
        assert (E' : b' = gz_self g) by exact (HINJ b' (gz_self g) kS kS (DEF_IN b' Hb') (or_introl eq_refl) Lb' LkS eq_refl).
        subst b'. pose proof NDB as ND. unfold gz_blks in ND. rewrite EST in ND. cbn [gz_strm_blks] in ND.
        apply (nodup_cons_notin _ _ ND). apply in_cons. repeat (apply in_or_app; right). exact Hb'.
      - rewrite SPM.
        eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S TB 32 DEND_STACK_SU 0 m m);
          [lia| exact (proj1 HDDE)| lia| lia| exact CP| exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN WM)| exact WM|
           exact MI| exact STK32| exact S16| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u d1] st1 ms1 (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                           & F1 & fc1 & m2 & LBL1 & E1 & CP1 & FP1 & _).
    subst ms1. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP1 as (DE1 & LK1 & LS1 & BK1).
    assert (DT1 : DState.d_t d1 = DState.d_t d) by (rewrite DE1; reflexivity).
    assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d) by (rewrite DE1; reflexivity).
    assert (DS1 : DState.d_sched32 d1 = DState.d_sched32 d) by (rewrite DE1; reflexivity).
    assert (DC1 : DState.d_cfg d1 = DState.d_cfg d) by (rewrite DE1; reflexivity).
    assert (DEF_OWNED : forall b, In b (gz_def_blks ds) -> In b (gz_owned g)).
    { intros b Hb. apply in_owned_strm. rewrite EST. exact Hb. }
    rewrite SPM in CP1.
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP1 USP); [| exact FR]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros [(b & k & Hb & Lk & Hk) | Hk].
        + destruct (HINB' b (DEF_IN b Hb)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
          destruct (BLW k Ik'). lia.
        + lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV0 (fun a H => False_ind _ H)
                  (fun i _ H => H) eq_refl eq_refl eq_refl CP1 STK2) as INV1.
    kb_keep CP1 RH1 HTP CFD CFD2 m2 SELFIN AP DEF_OWNED.
    kb_keep CP1 RH1 HTP CPA CPA2 m2 SELFIN AP DEF_OWNED.
    kb_keep CP1 RH1 HTP CIA CIA2 m2 SELFIN AP DEF_OWNED.
    kb_keep CP1 RH1 HTP COA COA2 m2 SELFIN AP DEF_OWNED.
    kb_keep CP1 RH1 HTP C120 C1202 m2 SELFIN AP DEF_OWNED.
    kb_keep CP1 RH1 HTP C128 C1282 m2 SELFIN AP DEF_OWNED.
    rewrite EOUT in BOUT. destruct BOUT as ((ko & Lko & Ako & Sko) & _).
    assert (NDL : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ [bo] ++ msg_blks g ++ gz_def_blks ds)).
    { pose proof NDB as ND. unfold gz_blks in ND. rewrite EIN, EOUT, EST in ND. cbn [gz_strm_blks] in ND. exact ND. }
    assert (BO_NI : ~ In bo (gz_def_blks ds)).
    { pose proof NDL as ND. do 2 apply nodup_app_r in ND.
      intros Hi. apply (nodup_app_disj [bo] _ bo ND (or_introl eq_refl)). apply in_or_app. right. exact Hi. }
    assert (BO_IN : In bo (gz_blks g)).
    { unfold gz_blks. rewrite EOUT. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. left. reflexivity. }
    destruct (HINB' bo BO_IN) as (ko' & Lko' & Iko). unfold GzCloseS.gzc_L in Lko. rewrite Lko in Lko'. injection Lko' as <-.
    destruct (BLW ko Iko) as (BO0 & BO1).
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzw_k1. cbv beta.
    eapply zseq_cps with
      (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g ++ [ZHooksD.ZF bi]).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT1.
      exact (runw_k2 _ _ _ _ _ l g ret1 r e' sy' SC bi). }
    assert (XB1 : forall a, (False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_def_blks ds) a
                                       \/ p + 136 + 56 <= a < p + 136 + 64)) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [[] | [(b & k & Hb & Lk & Hk) | Hk]].
      - destruct (HINB' b (DEF_IN b Hb)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
        exists k. split; [apply in_or_app; right; exact Ik'| lia].
      - apply SELFIN. lia. }
    pose proof CP1 as CP1'. destruct CP1' as ((_ & STKc1 & _) & _). rewrite USP in STKc1.
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (b := bo) (k := ko).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK1, (existsb_notin _ _ BO_NI). exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lko).
          * exists ko. split; [exact (BK1 bo ko BO_NI Lko)|].
            apply (LS1 ko Iko). intros b' Hb' Lb'. apply BO_NI.
            assert (E' : b' = bo) by exact (HINJ b' bo ko ko (DEF_IN b' Hb') BO_IN Lb' Lko eq_refl).
            subst b'. exact Hb'.
      - exact (BK1 bo ko BO_NI Lko).
      - rewrite unsigned_lit by lia. symmetry. exact Ako.
      - rewrite SPM.
        eapply (pre_k0 FREE_STACK_SU 0 TB m st d LB LBL ra _ sp tp fc lo B _ st1 d1 m2 LBL1 fc1);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact CP| exact INV1| exact XB1| exact DS1| exact DC1| exact DA1|
           exact STKc1| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u2 d2] st2 ms2 (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                           & F2 & fc2 & m3 & LBL2 & E2 & CP2 & FP2 & _).
    subst ms2. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP2 as (DE2 & LK2 & LS2 & BK2).
    assert (DT2 : DState.d_t d2 = DState.d_t d) by (rewrite DE2; exact DT1).
    assert (DA2 : DState.d_alloc_n d2 = DState.d_alloc_n d) by (rewrite DE2; exact DA1).
    assert (DS2 : DState.d_sched32 d2 = DState.d_sched32 d) by (rewrite DE2; exact DS1).
    assert (DC2 : DState.d_cfg d2 = DState.d_cfg d) by (rewrite DE2; exact DC1).
    assert (BKo : bmapS (DState.d_blocks d1) LBL1 bo = Some ko) by exact (BK1 bo ko BO_NI Lko).
    assert (OWNo : forall x, In x [bo] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_out g bo oo EOUT)).
    rewrite SPM in CP2.
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP); [| exact FR2]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a Lko BKo) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lko in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK3 : stk psegsUS m3 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV1 XB1
                  (tls_ok _ _ _ _ _ HRH HTP XB1) DS1 DC1 DA1 CP2 STK3) as INV2.
    pose proof CP1 as CP1''. destruct CP1'' as ((_ & _ & _ & RH2 & _) & _).
    assert (SELF_NX : ~ In (gz_self g) ([gz_path_blk g] ++ [bi] ++ [bo] ++ msg_blks g ++ gz_def_blks ds))
      by exact (nodup_cons_notin _ _ NDL).
    assert (IkS1 : In kS LBL1).
    { apply (LS1 kS IkS). intros b' Hb' Lb'. apply SELF_NX.
      assert (E' : b' = gz_self g) by exact (HINJ b' (gz_self g) kS kS (DEF_IN b' Hb') SELF_IN Lb' LkS eq_refl).
      subst b'. repeat (apply in_or_app; right). exact Hb'. }
    assert (SELFIN1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS1| lia]. }
    kb_keep1 CP2 RH2 HTP CFD2 CFD3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP CPA2 CPA3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP CIA2 CIA3 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP C1202 C1203 m3 SELFIN1 AP Lko BKo OWNo.
    kb_keep1 CP2 RH2 HTP C1282 C1283 m3 SELFIN1 AP Lko BKo OWNo.
     
    assert (BI_NX : ~ In bi ([bo] ++ msg_blks g ++ gz_def_blks ds)).
    { pose proof NDL as ND. apply nodup_app_r in ND. exact (nodup_app_disj [bi] _ bi ND (or_introl eq_refl)). }
    assert (BI_NI : ~ In bi (gz_def_blks ds)) by (intros Hi; apply BI_NX; apply in_or_app; right; apply in_or_app; right; exact Hi).
    assert (BI_NIo : ~ In bi [bo]) by (intros Hi; apply BI_NX; apply in_or_app; left; exact Hi).
    assert (BKi1 : bmapS (DState.d_blocks d1) LBL1 bi = Some ki) by exact (BK1 bi ki BI_NI Lki).
    assert (BKi2 : bmapS (DState.d_blocks d2) LBL2 bi = Some ki) by exact (BK2 bi ki BI_NIo BKi1).
    assert (Iki1 : In ki LBL1).
    { apply (LS1 ki Iki). intros b' Hb' Lb'. apply BI_NI.
      assert (E' : b' = bi) by exact (HINJ b' bi ki ki (DEF_IN b' Hb') BI_IN Lb' Lki eq_refl). subst b'. exact Hb'. }
    assert (Iki2 : In ki LBL2).
    { apply (LS2 ki Iki1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as Eki.
      apply BI_NIo. left. exact (HINJ bo bi ko ki BO_IN BI_IN Lko Lki (f_equal blk_id Eki)). }
    assert (XB2 : forall a, ((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_def_blks ds) a
                                        \/ p + 136 + 56 <= a < p + 136 + 64))
                             \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB1 a H)|]. apply (fp_single _ _ _ _ a Lko BKo) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lko in Lk. injection Lk as <-.
      exists ko. split; [apply in_or_app; right; exact Iko| lia]. }
    pose proof CP2 as CP2'. destruct CP2' as ((_ & STKc2 & _) & _). rewrite USP in STKc2.
     
    to_evtU. zstep. zstep. apply evt_done.
    unfold gzw_k2. cbv beta.
    eapply zseq_cps with (l2 := ZHooksD.ZF (gz_self g) :: ZHooksD.ZF (gz_path_blk g) :: msglog g).
    { reflexivity. }
    { intros l. cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs_errno]. rewrite DT2.
      exact (runw_k3 _ _ _ _ _ l g ret1 r e' sy' SC). }
    eapply implM_mono.
    { eapply HFREE with (LB := LB) (LBL := LBL2) (lo := lo) (B := B) (b := bi) (k := ki).
      - unfold GzCloseCalleeS.ids_listed. split.
        + constructor; [intros Hn; inversion Hn| constructor].
        + intros b [<-|[]]. split.
          * rewrite LK2, (existsb_notin _ _ BI_NIo), LK1, (existsb_notin _ _ BI_NI).
            exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lki).
          * exists ki. split; [exact BKi2| exact Iki2].
      - exact BKi2.
      - rewrite unsigned_lit by lia. symmetry. exact Aki.
      - rewrite SPM.
        eapply (pre_k0 FREE_STACK_SU 0 TB m st d LB LBL ra _ sp tp fc lo B _ st2 d2 m3 LBL2 fc2);
          [exact (proj1 HDFR)| exact (proj2 HDFR)| lia| exact CP| exact INV2| exact XB2| exact DS2| exact DC2| exact DA2|
           exact STKc2| rewrite unsigned_lit by lia; reflexivity]. }
     
    intros [u3 d3] st3 ms3 (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c
                           & F4 & fc3 & m4 & LBL3 & E3 & CP3 & FP3 & _).
    subst ms3. cbn [snd].
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    destruct FP3 as (DE3 & LK3 & LS3 & BK3).
    assert (DT3 : DState.d_t d3 = DState.d_t d) by (rewrite DE3; exact DT2).
    assert (DA3 : DState.d_alloc_n d3 = DState.d_alloc_n d) by (rewrite DE3; exact DA2).
    assert (DS3 : DState.d_sched32 d3 = DState.d_sched32 d) by (rewrite DE3; exact DS2).
    assert (DC3 : DState.d_cfg d3 = DState.d_cfg d) by (rewrite DE3; exact DC2).
    assert (OWNi : forall x, In x [bi] -> In x (gz_owned g)) by (intros x [<-|[]]; exact (in_owned_in g bi si EIN)).
    rewrite SPM in CP3.
    assert (FR4 : rw_cells psegsUS m4 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP3 USP); [| exact FR3]. intros a Hza. cbn [cells_size csize] in Hza. split.
      - intros Hx. apply (fp_single _ _ _ _ a Lki BKi2) in Hx. destruct Hx as (b & k & [<-|[]] & Lk & Hk).
        rewrite Lki in Lk. injection Lk as <-. lia.
      - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
    assert (STK4 : stk psegsUS m4 (bv_unsigned sp - 32) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsUS m4 _ _ FR4) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP INV2 XB2
                  (tls_ok _ _ _ _ _ HRH HTP XB2) DS2 DC2 DA2 CP3 STK4) as INV3.
    pose proof CP2 as CP2''. destruct CP2'' as ((_ & _ & _ & RH3 & _) & _).
    assert (IkS2 : In kS LBL2).
    { apply (LS2 kS IkS1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as Eko.
      apply SELF_NX. assert (E' : bo = gz_self g) by exact (HINJ bo (gz_self g) ko kS BO_IN SELF_IN Lko LkS (f_equal blk_id Eko)).
      rewrite <- E'. apply in_or_app; right. apply in_or_app; right. left. reflexivity. }
    assert (SELFIN2 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL2) a).
    { intros a Hza. exists kS. split; [apply in_or_app; right; exact IkS2| lia]. }
    kb_keep1 CP3 RH3 HTP CFD3 CFD4 m4 SELFIN2 AP Lki BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP CPA3 CPA4 m4 SELFIN2 AP Lki BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP C1203 C1204 m4 SELFIN2 AP Lki BKi2 OWNi.
    kb_keep1 CP3 RH3 HTP C1283 C1284 m4 SELFIN2 AP Lki BKi2 OWNi.
    assert (XB3 : forall a, (((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_def_blks ds) a
                                         \/ p + 136 + 56 <= a < p + 136 + 64))
                              \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bi] a) -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a [H|H]; [exact (XB2 a H)|]. apply (fp_single _ _ _ _ a Lki BKi2) in H.
      destruct H as (b & k & [<-|[]] & Lk & Hk). rewrite Lki in Lk. injection Lk as <-.
      exists ki. split; [apply in_or_app; right; exact Iki| lia]. }
    pose proof CP3 as CP3'. destruct CP3' as ((_ & STKc3 & _) & _). rewrite USP in STKc3.
    assert (Iko1 : In ko LBL1).
    { apply (LS1 ko Iko). intros b' Hb' Lb'. apply BO_NI.
      assert (E' : b' = bo) by exact (HINJ b' bo ko ko (DEF_IN b' Hb') BO_IN Lb' Lko eq_refl). subst b'. exact Hb'. }
    assert (MSGF : forall bm sm, gz_msg g = GzMsg bm sm -> exists km,
               bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL /\ In km LBL1 /\ In km LBL2 /\ In km LBL3
               /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ ZHooksD.blk_lookup bm (DState.d_blocks d3) <> None
               /\ ~ In bm (gz_def_blks ds) /\ ~ In bm [bo] /\ ~ In bm [bi] /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
    { intros bm sm EMSG.
      assert (NDL' : NoDup ([gz_self g; gz_path_blk g] ++ [bi] ++ [bo] ++ [bm] ++ gz_def_blks ds))
        by (pose proof NDL as ND; unfold msg_blks in ND; rewrite EMSG in ND; exact ND).
      assert (BM_IN : In bm (gz_blks g)).
      { unfold gz_blks. rewrite EIN, EOUT, EMSG. do 3 (apply in_or_app; right). apply in_or_app; left. left. reflexivity. }
      assert (BM_NI : ~ In bm (gz_def_blks ds)).
      { pose proof NDL' as ND. do 3 apply nodup_app_r in ND. exact (nodup_app_disj [bm] _ bm ND (or_introl eq_refl)). }
      assert (BO_NM : ~ In bm [bo]).
      { pose proof NDL' as ND. do 2 apply nodup_app_r in ND. intros [E|[]].
        apply (nodup_app_disj [bo] _ bo ND (or_introl eq_refl)). apply in_or_app; left. left. exact (eq_sym E). }
      assert (BI_NM : ~ In bm [bi]).
      { pose proof NDL' as ND. apply nodup_app_r in ND. intros [E|[]].
        apply (nodup_app_disj [bi] _ bi ND (or_introl eq_refl)). apply in_or_app; right. apply in_or_app; left. left.
        exact (eq_sym E). }
      destruct (HINB' bm BM_IN) as (km & Lkm & Ikm).
      exists km. split; [exact Lkm|]. split; [exact Ikm|].
      assert (Ikm1 : In km LBL1).
      { apply (LS1 km Ikm). intros b' Hb' Lb'. apply BM_NI.
        assert (E' : b' = bm) by exact (HINJ b' bm km km (DEF_IN b' Hb') BM_IN Lb' Lkm eq_refl). subst b'. exact Hb'. }
      assert (Ikm2 : In km LBL2).
      { apply (LS2 km Ikm1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as E.
        apply BO_NM. left. exact (HINJ bo bm ko km BO_IN BM_IN Lko Lkm (f_equal blk_id E)). }
      assert (Ikm3 : In km LBL3).
      { apply (LS3 km Ikm2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as E.
        apply BI_NM. left. exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (f_equal blk_id E)). }
      split; [exact Ikm1|]. split; [exact Ikm2|]. split; [exact Ikm3|].
      split; [exact (BK3 bm km BI_NM (BK2 bm km BO_NM (BK1 bm km BM_NI Lkm)))|].
      split.
      { rewrite LK3, (existsb_notin _ _ BI_NM), LK2, (existsb_notin _ _ BO_NM), LK1, (existsb_notin _ _ BM_NI).
        exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkm). }
      split; [exact BM_NI|]. split; [exact BO_NM|]. split; [exact BI_NM|].
      split; [exact (in_owned_msg g bm sm EMSG)| exact BM_IN]. }
    assert (MSG4 : msg_ok psegsUS m4 (bmapS (DState.d_blocks d3) LBL3) g ma).
    { pose proof MSGOK as M0. unfold msg_ok in M0 |- *.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG; [exact M0|].
      destruct M0 as (HE & (km0 & Lkm0 & Akm & Skm) & CM). unfold GzCloseS.gzc_L in Lkm0.
      destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm1 & Ikm2 & Ikm3 & BKm3 & _ & BM_NI & BO_NM & BI_NM & OWNm & BM_IN).
      rewrite Lkm in Lkm0. injection Lkm0 as <-. destruct (BLW km Ikm) as (BM0 & BM1).
      split; [exact HE|]. split; [exists km; split; [exact BKm3| split; [exact Akm| exact Skm]]|].
      assert (DJ : forall st0 LBX m0 k', RHEAP st0 (LB ++ LBX) m0 -> In km LBX -> In k' LBX -> blk_id km <> blk_id k' ->
                     forall a, ma <= a < ma + Z.of_nat (length sm + 1) -> ~ (blk_addr k' <= a < blk_addr k' + blk_size k')).
      { intros st0 LBX m0 k' RH0 I1 I2 NE a Ha. apply (GzCloseRWalkU.blk_disj RHEAP GZ_RHEAP_DISJ st0 (LB ++ LBX) m0 km k' RH0);
          [apply in_or_app; right; exact I1| apply in_or_app; right; exact I2| exact NE| lia]. }
       
      apply (keep_blk st LB LBL _ tp _ lo m st1 d1 m2 LBL1 fc1 B ma _ CP1 RH1 HTP) in CM.
      2: {
        intros a Ha. cbn [cells_size csize] in Ha. split.
        { exists km. split; [apply in_or_app; right; exact Ikm| lia]. }
        intros [(b' & k' & Hb' & Lk' & Hk') | Hk'].
        - destruct (HINB' b' (DEF_IN b' Hb')) as (k'' & Lk'' & Ik''). rewrite Lk' in Lk''. injection Lk'' as <-.
          refine (DJ st LBL m k' RH1 Ikm Ik'' _ a ltac:(lia) Hk'). intros E. apply BM_NI.
          assert (E' : bm = b') by exact (HINJ bm b' km k' BM_IN (DEF_IN b' Hb') Lkm Lk' E). subst b'. exact Hb'.
        - destruct (AP bm km OWNm Lkm); lia. }
       
      apply (keep_blk st1 LB LBL1 _ tp _ lo m2 st2 d2 m3 LBL2 fc2 B ma _ CP2 RH2 HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm1| lia]|];
           intros Hx; apply (fp_single _ _ _ _ a Lko BKo) in Hx; destruct Hx as (b' & k' & [<-|[]] & Lk' & Hk');
           rewrite Lko in Lk'; injection Lk' as <-;
           refine (DJ st1 LBL1 m2 ko RH2 Ikm1 Iko1 _ a ltac:(lia) Hk'); intros E; apply BO_NM; left;
           exact (HINJ bo bm ko km BO_IN BM_IN Lko Lkm (eq_sym E))].
       
      apply (keep_blk st2 LB LBL2 _ tp _ lo m3 st3 d3 m4 LBL3 fc3 B ma _ CP3 RH3 HTP) in CM;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [exists km; split; [apply in_or_app; right; exact Ikm2| lia]|];
           intros Hx; apply (fp_single _ _ _ _ a Lki BKi2) in Hx; destruct Hx as (b' & k' & [<-|[]] & Lk' & Hk');
           rewrite Lki in Lk'; injection Lk' as <-;
           refine (DJ st2 LBL2 m3 ki RH3 Ikm2 Iki2 _ a ltac:(lia) Hk'); intros E; apply BI_NM; left;
           exact (HINJ bi bm ki km BI_IN BM_IN Lki Lkm (eq_sym E))].
      exact CM. }
    assert (MFL : GzCloseCalleeS.ids_listed bmapS d3 LBL3 (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.ids_listed, GzCloseCalleeS.msg_frees, gz_msg_freed.
      destruct (gz_msg g) as [|bm sm] eqn:EMSG.
      - split; [constructor| intros b []].
      - destruct (gz_err g =? Z_MEM_ERROR).
        + split; [constructor| intros b []].
        + destruct (MSGF bm sm eq_refl) as (km & Lkm & Ikm & Ikm1 & Ikm2 & Ikm3 & BKm3 & LKm3 & _).
          split; [constructor; [intros Hn; inversion Hn| constructor]|].
          intros b [<-|[]]. split; [exact LKm3| exists km; split; [exact BKm3| exact Ikm3]]. }
    assert (PATH_NX : ~ In (gz_path_blk g) ([bi] ++ [bo] ++ msg_blks g ++ gz_def_blks ds)).
    { pose proof (nodup_app_r [gz_self g] _ NDL) as ND. exact (nodup_cons_notin _ _ ND). }
    assert (P_NI : ~ In (gz_path_blk g) (gz_def_blks ds)) by (intros Hi; apply PATH_NX; do 3 (apply in_or_app; right); exact Hi).
    assert (P_NO : ~ In (gz_path_blk g) [bo]) by (intros Hi; apply PATH_NX; apply in_or_app; right; apply in_or_app; left; exact Hi).
    assert (P_NIi : ~ In (gz_path_blk g) [bi]) by (intros Hi; apply PATH_NX; apply in_or_app; left; exact Hi).
    assert (P_NM : ~ In (gz_path_blk g) (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply PATH_NX. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
    assert (BKp3 : bmapS (DState.d_blocks d3) LBL3 (gz_path_blk g) = Some kp)
      by exact (BK3 _ kp P_NIi (BK2 _ kp P_NO (BK1 _ kp P_NI Lkp))).
    assert (Ikp1 : In kp LBL1).
    { apply (LS1 kp Ikp). intros b' Hb' Lb'. apply P_NI.
      assert (E' : b' = gz_path_blk g) by exact (HINJ b' _ kp kp (DEF_IN b' Hb') PATH_IN Lb' Lkp eq_refl). subst b'. exact Hb'. }
    assert (Ikp2 : In kp LBL2).
    { apply (LS2 kp Ikp1). intros b' [<-|[]] Lb'. rewrite BKo in Lb'. injection Lb' as E.
      apply P_NO. left. exact (HINJ bo _ ko kp BO_IN PATH_IN Lko Lkp (f_equal blk_id E)). }
    assert (Ikp3 : In kp LBL3).
    { apply (LS3 kp Ikp2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as E.
      apply P_NIi. left. exact (HINJ bi _ ki kp BI_IN PATH_IN Lki Lkp (f_equal blk_id E)). }
    assert (LKp3 : ZHooksD.blk_lookup (gz_path_blk g) (DState.d_blocks d3) <> None).
    { rewrite LK3, (existsb_notin _ _ P_NIi), LK2, (existsb_notin _ _ P_NO), LK1, (existsb_notin _ _ P_NI).
      exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lkp). }
    assert (S_NIi : ~ In (gz_self g) [bi])
      by (intros Hi; apply SELF_NX; apply in_or_app; right; apply in_or_app; left; exact Hi).
    assert (S_NO : ~ In (gz_self g) [bo])
      by (intros Hi; apply SELF_NX; do 2 (apply in_or_app; right); apply in_or_app; left; exact Hi).
    assert (S_NI : ~ In (gz_self g) (gz_def_blks ds)) by (intros Hi; apply SELF_NX; do 4 (apply in_or_app; right); exact Hi).
    assert (S_NM : ~ In (gz_self g) (GzCloseCalleeS.msg_frees g)).
    { unfold GzCloseCalleeS.msg_frees, gz_msg_freed. intros Hi. apply SELF_NX. do 3 (apply in_or_app; right).
      apply in_or_app; left. unfold msg_blks. destruct (gz_msg g); [destruct Hi|].
      destruct (gz_err g =? Z_MEM_ERROR); [destruct Hi| exact Hi]. }
    assert (BKS3 : bmapS (DState.d_blocks d3) LBL3 (gz_self g) = Some kS)
      by exact (BK3 _ kS S_NIi (BK2 _ kS S_NO (BK1 _ kS S_NI LkS))).
    assert (IkS3 : In kS LBL3).
    { apply (LS3 kS IkS2). intros b' [<-|[]] Lb'. rewrite BKi2 in Lb'. injection Lb' as Eki.
      apply SELF_NX. assert (E' : bi = gz_self g) by exact (HINJ bi (gz_self g) ki kS BI_IN SELF_IN Lki LkS (f_equal blk_id Eki)).
      rewrite <- E'. apply in_or_app; right. left. reflexivity. }
    assert (LKS3 : ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d3) <> None).
    { rewrite LK3, (existsb_notin _ _ S_NIi), LK2, (existsb_notin _ _ S_NO), LK1, (existsb_notin _ _ S_NI).
      exact (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS). }
    assert (MSGF3 : forall bm sm, gz_msg g = GzMsg bm sm -> exists km, bmapS (DState.d_blocks d) LBL bm = Some km /\ In km LBL
               /\ bmapS (DState.d_blocks d3) LBL3 bm = Some km /\ In bm (gz_owned g) /\ In bm (gz_blks g)).
    { intros bm sm EM. destruct (MSGF bm sm EM) as (km & Lkm & Ikm & _ & _ & _ & BKm3 & _ & _ & _ & _ & OWNm & BM_IN).
      exists km. split; [exact Lkm|]. split; [exact Ikm|]. split; [exact BKm3|]. split; [exact OWNm| exact BM_IN]. }
    assert (XF3 : forall a, (((False \/ (gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_def_blks ds) a
                                         \/ p + 136 + 56 <= a < p + 136 + 64))
                              \/ gz_blks_fp (bmapS (DState.d_blocks d1) LBL1) [bo] a)
                             \/ gz_blks_fp (bmapS (DState.d_blocks d2) LBL2) [bi] a) ->
              GzStateP.gzfp (GzCloseS.gzc_L bmapS d LBL) p g a \/ gz_blks_fp (GzCloseS.gzc_L bmapS d LBL) [gz_self g] a).
    { intros a [[[[]|[(b & k & Hb & Lk & Hk)|Hk]]|H]|H].
      - left. right. exists b, k. split; [exact (DEF_IN b Hb)|].
        split; [intros E; apply S_NI; rewrite <- E; exact Hb|]. split; [exact Lk| exact Hk].
      - left. left. lia.
      - apply (fp_single _ _ _ _ a Lko BKo) in H. destruct H as (b & k & [<-|[]] & Lk & Hk).
        left. right. exists bo, k. split; [exact BO_IN|]. split; [intros E; apply S_NO; left; exact E|].
        split; [exact Lk| exact Hk].
      - apply (fp_single _ _ _ _ a Lki BKi2) in H. destruct H as (b & k & [<-|[]] & Lk & Hk).
        left. right. exists bi, k. split; [exact BI_IN|]. split; [intros E; apply S_NIi; left; exact E|].
        split; [exact Lk| exact Hk]. }
    assert (LC1 : forall k, In k LBL -> In k LBL1 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d LBL LBL LBL1 (gz_def_blks ds) _ _ LS1 _ (fun k Hk => or_introl Hk)).
      intros b k Hb Lb. split; [exact (DEF_IN b Hb)| exact Lb]. }
    assert (LC2 : forall k, In k LBL -> In k LBL2 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d1 LBL LBL1 LBL2 [bo] _ _ LS2 _ LC1).
      intros b k [<-|[]] Lb. rewrite BKo in Lb. injection Lb as <-. split; [exact BO_IN| exact Lko]. }
    assert (LC3 : forall k, In k LBL -> In k LBL3 \/ exists b, In b (gz_blks g) /\ GzCloseS.gzc_L bmapS d LBL b = Some k).
    { refine (lc_step d2 LBL LBL2 LBL3 [bi] _ _ LS3 _ LC2).
      intros b k [<-|[]] Lb. rewrite BKi2 in Lb. injection Lb as <-. split; [exact BI_IN| exact Lki]. }
    exact (gzw_tail2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B TB
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m4 st3 d3 LBL3 _ kS kp pa ma ret1 r e' sy' jk
              eq_refl Hp Hal ltac:(lia) ltac:(lia) R1R HTB CP AP HINJ LkS AkS SkS IkS Lkp Akp Ikp SC INV3 XB3 XF3 LC3
              DT3 DA3 DS3 DC3 FR4 STKc3 CFD4 CPA4 C1204 C1284 MSG4 MFL MSGF3 BKp3 Ikp3 LKp3 BKS3 IkS3 LKS3 P_NM S_NM SNEP).
  Qed.

   
  Lemma wh_fp_listed : forall m d LBL p g, GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL p g (_ & HR & _ & _ & HIN) a Ha.
    destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BSELF & _).
    destruct HIN as (_ & HINB & _).
    destruct Ha as [Hs | (b & k & Hb & _ & Lk & Hk)].
    - destruct BSELF as (k0 & Lk0 & Ak0 & Sk0). destruct (HINB _ (or_introl eq_refl)) as (k1 & Lk1 & Ik1).
      rewrite Lk0 in Lk1. injection Lk1 as <-. exists k0. split; [exact Ik1| lia].
    - destruct (HINB b Hb) as (k1 & Lk1 & Ik1). rewrite Lk in Lk1. injection Lk1 as <-. exists k. split; [exact Ik1| exact Hk].
  Qed.

  

  Lemma cpost_restrict : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall a, X a -> X' a \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks LBL a)) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) XX.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) m m').
    { apply (GZ_RPRES_RESTRICT _ _ _ _ _ _ RP). intros a [H|H] HC; [| right; exact H].
      destruct (XX a H) as [H'|[HN _]]; [left; exact H'| exfalso; exact (HN HC)]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right]. intros a Ha.
      destruct (XX a (H a Ha)) as [H'|[_ HN]]; [exact H'| exfalso; apply HN; exists k; split; [exact Hk| exact Ha]]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.

  

  Section HeadInv.
    Variables (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (ra sp tp : word) (fc : bv 32)
              (lo B : Z) (s0 s1 : word) (jk : list byte).
    Hypothesis CP : cpre GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S m st d LB LBL ra sp tp fc lo B.
    Hypothesis WH : GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g.

    Definition XeW (a : Z) : Prop := GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a.
    Definition FrW (a : Z) : Prop := ~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks LBL a.
    Definition XcW (a : Z) : Prop := XeW a \/ FrW a.
    Definition lkeepW (d1 : DS) (LBL1 : list block) : Prop :=
      forall x e k, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
        bmapS (DState.d_blocks d) LBL x = Some k -> In k LBL -> In k LBL1.
    Definition INVW (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst) : Prop :=
      (forall T, 0 <= T -> DState.d_alloc_n d1 + T < 2^31 ->
         cpre GzCloseS.GZCLOSE_STACK_S T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B)
      /\ cpost sp tp LB LBL XcW lo m st1 d1 m1 LBL1 fc1 B
      /\ GzCallP.gz_bkeep d d1 LBL XeW
      /\ lkeepW d1 LBL1
      /\ (forall a, GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a -> XeW a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a)
      /\ rw_cells psegsUS m1 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]
      /\ DState.d_alloc_n d <= DState.d_alloc_n d1
      /\ GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m1 d1 LBL1 p g1
      /\ gz_self g1 = gz_self g
      /\ GzKeepSeqP.gz_oldkeep d d1
      /\ OwnKeepW.gz_ownkeep (gz_blks g) d d1
      /\ (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).

     
    Lemma invw_init : forall m0, Frame.munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m0 -> Frame.wmono psegsUS m m0 ->
      mem_inv psegsUS m0 -> stk psegsUS m0 lo (bv_unsigned sp) ->
      rw_cells psegsUS m0 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra] ->
      INVW m0 st d LBL fc g.
    Proof.
      intros m0 MU WM0 MI0 ST0 FR0.
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0.
      pose proof (inv_init _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP MU WM0 MI0 ST0) as INV0.
      assert (FPB : forall a, XeW a -> 0 <= a < ATOP).
      { intros a Ha. destruct (wh_fp_listed _ _ _ _ _ WH a Ha) as (k & Ik & Hk).
        destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HRH (in_or_app _ _ _ (or_intror Ik))) as (B0 & _ & B1). lia. }
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR0 (conj _ (conj _ (conj eq_refl _))))))))).
      - intros T HT0 HT.
        exact (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                 GzCloseS.GZCLOSE_STACK_S GzCloseM.GZCLOSE_TICKS_S GzCloseS.GZCLOSE_STACK_S T
                 m st d LB LBL ra ra sp tp fc lo B (fun _ => False) st d m0 LBL fc CP INV0
                 (fun a H => False_ind _ H) (fun i _ H => H) ltac:(lia) HRA eq_refl eq_refl ltac:(lia) HT).
      - exact (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV0 (fun a H => False_ind _ H)).
      - intros x e L0. left. exact L0.
      - intros x e k _ _ _ Ik. exact Ik.
      - intros a Ha. left. exact Ha.
      - lia.
      - apply (whandle_agree m m0 d LBL p g WH WM0). intros a Ha. destruct (FPB a Ha) as (A0 & A1).
        apply (GzCloseRWalkU.munch1w m m0 (bv_unsigned sp - 32) (bv_unsigned sp) _ MU).
        rewrite wa_unsigned by lia. left. lia.
      - refine (conj _ (conj _ _)); [intros x e _ E; exact E| intros x e _ E; exact E| intros b Hb; left; exact Hb].
    Qed.

    

    Lemma invw_post : forall m1 st1 d1 LBL1 fc1 g1 m2 st2 d2 LBL2 fc2 g2,
      INVW m1 st1 d1 LBL1 fc1 g1 -> DState.d_alloc_n d1 < 2^31 ->
      cpost (Z_to_bv 64 (bv_unsigned sp - 32)) tp LB LBL1 (GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1) lo
        m1 st2 d2 m2 LBL2 fc2 B ->
      GzCallP.gz_bkeep d1 d2 LBL1 (GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1) ->
      GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 -> GzKeepSeqP.gz_oldkeep d1 d2 -> OwnKeepW.gz_ownkeep (gz_blks g1) d1 d2 ->
      GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m2 d2 LBL2 p g2 -> gz_self g2 = gz_self g1 ->
      (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
      DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
      DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
      INVW m2 st2 d2 LBL2 fc2 g2.
    Proof.
      intros m1 st1 d1 LBL1 fc1 g1 m2 st2 d2 LBL2 fc2 g2 INV AL1 CPk BK LK OK OWN HW2 Eself BREL Esc Ecf AM.
      destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      assert (DP32 : 32 <= GzCloseS.GZCLOSE_STACK_S) by (unfold GzCloseS.GZCLOSE_STACK_S; lia).
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32)
        by (rewrite unsigned_lit by lia; reflexivity).
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as PRE1.
      pose proof PRE1 as PRE1x. destruct PRE1x as ((RH1 & LR1 & _) & _).
      pose proof CPc as CPcx. destruct CPcx as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & LVc) & _ & ND1 & IDS1).
      pose proof CPk as CPkx. destruct CPkx as ((MI2 & _ & _ & RH2 & LR2 & _ & _ & _ & _ & LV2) & _ & ND2 & _).
      set (X2 := GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1) in *.
      assert (X2in : forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL1) a).
      { intros a Ha. destruct (wh_fp_listed _ _ _ _ _ WH1 a Ha) as (k & Ik & Hk).
        exists k. split; [apply in_or_app; right; exact Ik| exact Hk]. }
      assert (X2b : forall a, X2 a -> 0 <= a < ATOP).
      { intros a Ha. destruct (X2in a Ha) as (k & Ik & Hk).
        destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (B0 & _ & B1). lia. }
      assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 32) [CB 8 jk; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPk USP); [| exact FR]. intros a Hza. cbn [cells_size csize] in Hza.
        split.
        - intros Hx. pose proof (X2b a Hx). lia.
        - exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP32 CP a ltac:(lia)). }
      assert (STK2 : stk psegsUS m2 (bv_unsigned sp - 32) (bv_unsigned sp)).
      { pose proof (Frame.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp - 32 + Z.of_nat (8 + (8 + (8 + (8 + 0))))) with (bv_unsigned sp) in SK by lia. exact SK. }
      pose proof (GzDpostSeqP.gz_call_post_seq psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                    GZ_RPRES_WEAKEN GzCloseS.GZCLOSE_STACK_S m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - 32)) tp lo B
                    m1 m2 m2 X2 X2 st2 d2 LBL2 fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _)
                    (Frame.wmono_refl _ _) CPk (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2
                    ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
      assert (X2T : forall i, 0 <= i < 8 -> ~ X2 (bv_unsigned tp - 48 + i)) by exact (tls_ok st1 (LB ++ LBL1) m1 tp X2 RH1 HTP X2in).
      assert (X2Xc : forall a, X2 a -> XcW a).
      { intros a Ha. destruct (FP a Ha) as [He|Hn]; [left; exact He| right]. split.
        - apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL) (LB ++ LBL1) m1 (bv_unsigned sp) a RH1 (X2in a Ha) Hn).
          pose proof (X2b a Ha). lia.
        - intros (k & Ik & Hk). apply Hn. exists k. split; [apply in_or_app; right; exact Ik| exact Hk]. }
      assert (AN2 : DState.d_alloc_n d <= DState.d_alloc_n d2) by lia.
      assert (ES2 : gz_self g2 = gz_self g) by congruence.
      unfold INVW.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj FR2 (conj AN2 (conj HW2 (conj ES2 _))))))))).
      - intros T HT0 HT.
        exact (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                 GzCloseS.GZCLOSE_STACK_S 0 GzCloseS.GZCLOSE_STACK_S T m1 st1 d1 LB LBL1 ra ra sp tp fc1 lo B X2 st2 d2 m2 LBL2
                 fc2 PRE1 P2S X2in X2T ltac:(lia) HRA Esc Ecf AM HT).
      - destruct CPc as (DPc & _). destruct P2S as (DP2 & XP2 & ND2' & ID2).
        pose proof (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 XcW X2 lo B m m1 m2 st1 st2 d1 d2
                      DPc DP2 LVc) as DT.
        exact (cpost_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DT (conj XP2 (conj ND2' ID2)))
                 (fun a H => match H with or_introl h => h | or_intror h => X2Xc a h end)).
      - intros x e L0. destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
        destruct (BK x e Ld) as [Ld'|HX2]; [left; exact Ld'| right].
        intros k Hk Eid a Ha.
        destruct (LVc k Hk) as [HkL|HXc].
        + destruct (FP a (HX2 k HkL Eid a Ha)) as [He|Hn]; [exact He|].
          exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
        + destruct (HXc a Ha) as [He|[_ HnL]]; [exact He|].
          exfalso. apply HnL. exists k. split; [exact Hk| exact Ha].
      - intros x e k E0 E2 Lx Ik.
        assert (Xold : Z.of_N x < DState.d_alloc_n d).
        { pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ E0) as Hx. apply in_map_iff in Hx.
          destruct Hx as [[y q] [Ey Hy]]. cbn in Ey. subst y. destruct HIDS as [HL _].
          rewrite Forall_forall in HL. exact (HL _ Hy). }
        pose proof (OK x e ltac:(lia) E2) as E1.
        pose proof (LK0 x e k E0 E1 Lx Ik) as Ik1.
        assert (NDL1 : List.NoDup (map blk_id LBL1)).
        { pose proof (NODUP st1 (LB ++ LBL1) m1 RH1) as NDA. rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
        pose proof (BKEEP _ _ _ _ x k LREL LR1 NDL1 Lx (eq_trans E1 (eq_sym E0)) Ik1) as Lx1.
        exact (LK x e k E1 E2 Lx1).
      - intros a Ha.
        destruct (FKS st2 d1 d2 LB LBL1 LBL2 m2 p g1 g2 X2 RH2 LR1 ND1 LR2 ND2 LV2 BK IDS1 Eself BREL a Ha) as [H1|[H1|H1]].
        + exact (FP a H1).
        + exact (FP a H1).
        + destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL) a) as [(k0 & Hk0 & Ha0)|Hn]; [| right; exact Hn].
          apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
          * exfalso. apply H1. exists k0. split; [apply in_or_app; left; exact Hk0| exact Ha0].
          * destruct (LVc k0 Hk0) as [HkL|HXc].
            -- exfalso. apply H1. exists k0. split; [apply in_or_app; right; exact HkL| exact Ha0].
            -- destruct (HXc a Ha0) as [He|[_ HnL]]; [left; exact He|].
               exfalso. apply HnL. exists k0. split; [exact Hk0| exact Ha0].
      - refine (conj _ (conj _ _)).
        + intros x e Hx E2. apply OK0; [exact Hx|]. apply OK; [lia| exact E2].
        + intros x e NI E0. pose proof (OW0 x e NI E0) as E1.
          assert (Xold : Z.of_N x < DState.d_alloc_n d).
          { pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ E0) as Hx. apply in_map_iff in Hx.
            destruct Hx as [[y q] [Ey Hy]]. cbn in Ey. subst y. destruct HIDS as [HL _].
            rewrite Forall_forall in HL. exact (HL _ Hy). }
          apply OWN; [| exact E1]. intros Hx1. destruct (BR0 x Hx1) as [Hg|Hf]; [exact (NI Hg)| lia].
        + intros b Hb. destruct (BREL b Hb) as [H1|H1]; [exact (BR0 b H1)| right; lia].
    Qed.

    

    Lemma invw_join : forall m1 st1 d1 LBL1 fc1 g1 (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (res : Z * DS)
        (st' : PState) (ms' : machine_state),
      INVW m1 st1 d1 LBL1 fc1 g1 ->
      GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo m1 (GzCloseS.gzc_L bmapS d1 LBL1) p g1 B res st' ms' ->
      GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B res st' ms'.
    Proof.
      intros m1 st1 d1 LBL1 fc1 g1 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 [r d'] st' ms' INV POST.
      destruct INV as (P1 & CPc & BK0 & LK0 & FP & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & NDd & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      destruct HIDS as [HL _].
      pose proof (@ATOP_lo rc) as HA0.
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof CPc as CPcx. destruct CPcx as ((_ & _ & _ & RH1 & LR1 & _ & _ & _ & _ & LVc) & _ & ND1 & _).
      assert (NDL1 : List.NoDup (map blk_id LBL1)).
      { pose proof (NODUP st1 (LB ++ LBL1) m1 RH1) as NDA. rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      assert (OLD : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> Z.of_N x < DState.d_alloc_n d).
      { intros x e E0. pose proof (GzKeepSeqP.lookup_some_in_k _ _ _ E0) as Hx. apply in_map_iff in Hx.
        destruct Hx as [[y q] [Ey Hy]]. cbn in Ey. subst y. rewrite Forall_forall in HL. exact (HL _ Hy). }
       
      assert (KEEPE : forall x e k, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
                bmapS (DState.d_blocks d) LBL x = Some k -> In k LBL ->
                In k LBL1 /\ bmapS (DState.d_blocks d1) LBL1 x = Some k).
      { intros x e k E0 E1 Lx Ik. pose proof (LK0 x e k E0 E1 Lx Ik) as Ik1.
        exact (conj Ik1 (BKEEP _ _ _ _ x k LREL LR1 NDL1 Lx (eq_trans E1 (eq_sym E0)) Ik1)). }
       
      pose proof WH as (_ & HR & _ & _ & (_ & HINB & _)).
      destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BSELF & _).
      destruct BSELF as (kS & LkS & _ & _).
      destruct (HINB (gz_self g) (or_introl eq_refl)) as (kS' & LkS' & IkS). rewrite LkS in LkS'. injection LkS' as <-.
      pose proof WH1 as (_ & HR1 & _).
      destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BSELF1 & _).
      destruct BSELF1 as (kS1 & LkS1 & _ & _). rewrite ES1 in LkS1.
      assert (LS1 : bmapS (DState.d_blocks d1) LBL1 (gz_self g) = Some kS).
      { destruct (ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d)) as [e0|] eqn:E0;
          [| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LREL LkS E0)].
        destruct (ZHooksD.blk_lookup (gz_self g) (DState.d_blocks d1)) as [e1|] eqn:E1;
          [| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LR1 LkS1 E1)].
        pose proof (OK0 _ _ (OLD _ _ E0) E1) as E0'. rewrite E0 in E0'. injection E0' as <-.
        exact (proj2 (KEEPE _ _ _ E0 E1 LkS IkS)). }
      unfold GzCloseS.gzclose_post_s in POST |- *. cbv beta iota in POST |- *.
      destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL' & EMS &
                        CPb & LCb).
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
      split; [exact EMS|]. split.
      - destruct CPc as (DPc & _). destruct CPb as (DPb & XPb & NDb & IDb).
        pose proof (GzDpostSeqP.gz_dpost_trans psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL' XcW _ lo B m m1 m' st1 st' d1 d'
                      DPc DPb LVc) as DT.
        apply (cpost_restrict _ _ _ _ _ _ _ _ _ _ _ _ _ _ (conj DT (conj XPb (conj NDb IDb)))).
        intros a [[He|Hf]|[H1|H2]].
        + left. left. exact He.
        + right. exact Hf.
        + destruct (FP a H1) as [He|Hn]; [left; left; exact He|]. right.
          destruct (wh_fp_listed _ _ _ _ _ WH1 a H1) as (k1 & Ik1 & Hk1).
          destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k1 RH1 (in_or_app _ _ _ (or_intror Ik1))) as (B0 & _ & B1).
          split.
          * apply (GZ_RCLIENT_FRESH st1 (LB ++ LBL) (LB ++ LBL1) m1 (bv_unsigned sp) a RH1); [| exact Hn| lia].
            exists k1. split; [apply in_or_app; right; exact Ik1| exact Hk1].
          * intros (k0 & Ik0 & Hk0). apply Hn. exists k0. split; [apply in_or_app; right; exact Ik0| exact Hk0].
        + left. right. destruct H2 as (b & k & Hb & Lb & Ha). destruct Hb as [<-|[]].
          rewrite ES1 in Lb. unfold GzCloseS.gzc_L in Lb. rewrite LS1 in Lb. injection Lb as <-.
          exists (gz_self g), kS. split; [left; reflexivity|]. split; [exact LkS| exact Ha].
      - intros k Hk.
        destruct (NAMED (DState.d_blocks d) LBL k LREL NDd Hk) as (x & Lx).
        destruct (in_dec N.eq_dec x (gz_blks g)) as [Xg|Xn].
        { right. exists x. split; [exact Xg| exact Lx]. }
        destruct (ZHooksD.blk_lookup x (DState.d_blocks d)) as [e|] eqn:E0;
          [| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LREL Lx E0)].
        pose proof (OW0 x e Xn E0) as E1.
        destruct (KEEPE x e k E0 E1 Lx Hk) as (Ik1 & Lx1).
        destruct (LCb k Ik1) as [IkL | (b & Hb & Lb)]; [left; exact IkL|].
        exfalso. unfold GzCloseS.gzc_L in Lb.
        pose proof (BINJ _ _ _ _ _ LR1 ND1 NDL1 Lb Lx1) as Ebx. subst b.
        destruct (BR0 x Hb) as [Hg|Hf]; [exact (Xn Hg)|]. pose proof (OLD x e E0). lia.
    Qed.

     
    Lemma gzw_base : forall m1 st1 d1 LBL1 fc1 g1 (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ret1 : Z)
        (ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 : word) (F3 : bvmap 5 word),
      INVW m1 st1 d1 LBL1 fc1 g1 -> 0 < p -> p mod 8 = 0 -> - 2 ^ 31 <= ret1 < 2 ^ 31 ->
      DState.d_alloc_n d1 + Tg < 2 ^ 31 ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzw_tail_m g1 ret1 hk) d1) st1
        (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra3 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t03 t13 t23 (Z_to_bv 64 p) (Z_to_bv 64 ret1) a03 a13 a23 a33
                 a43 a53 a63 a73 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t33 t43 t53 t63)
            F3 (Z_to_bv 64 (AddrUS.f_gzclose_w + 104)) fc1 None m1 (seg_rom psegsUS)).
    Proof.
      intros m1 st1 d1 LBL1 fc1 g1 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ret1
        ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 INV Hp Hal R1R AT.
      pose proof HB as (_ & _ & _ & _ & _ & HTg0 & _).
      pose proof INV as (P1 & _ & _ & _ & _ & FR & _ & WH1 & _).
      pose proof (P1 Tg HTg0 AT) as CPT.
      pose proof CPT as CPx. destruct CPx as ((_ & _ & _ & _ & _ & (_ & ST & LOD & _) & _) & _).
      assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; unfold GzCloseS.GZCLOSE_STACK_S in *; lia).
      destruct (stk_carve psegsUS m1 lo (bv_unsigned sp) 32 ST C32) as [ST32 _].
      change (Z.of_nat 32) with 32 in ST32.
      eapply implM_mono.
      { exact (gzw_tail1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc1 m1 st1 d1 LB LBL1 p g1 lo B Tg ret1
                 ra3 t03 t13 t23 a03 a13 a23 a33 a43 a53 a63 a73 t33 t43 t53 t63 F3 jk Hp Hal R1R (Z.le_refl Tg) CPT WH1 FR ST32). }
      intros res st' ms' H. exact (invw_join m1 st1 d1 LBL1 fc1 g1 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 res st' ms' INV H).
    Qed.

    

    Lemma gzw_comp58 : forall m1 st1 d1 LBL1 fc1 g1 (ret0 : Z) (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (ra1 t01 t11 t21 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 : word) (F1 : bvmap 5 word),
      INVW m1 st1 d1 LBL1 fc1 g1 -> 0 < p -> p < 2 ^ 64 -> p mod 8 = 0 -> - 2 ^ 31 <= ret0 < 2 ^ 31 ->
      DState.d_alloc_n d1 - DState.d_alloc_n d <= (if gz_size g1 =? 0 then 7 else 8) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => ZIface.sbind (compx g1 hk) (fun x => mw_ck ret0 x hk)) d1) st1
        (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t01 t11 t21 (Z_to_bv 64 p) (Z_to_bv 64 ret0)
                 (Z_to_bv 64 p) (Z_to_bv 64 4) a21 a31 a41 a51 a61 a71 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t31 t41 t51 t61)
            F1 (Z_to_bv 64 (AddrUS.f_gzclose_w + 88)) fc1 None m1 (seg_rom psegsUS)).
    Proof.
      intros m1 st1 d1 LBL1 fc1 g1 ret0 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        ra1 t01 t11 t21 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 F1 INV Hp HpW Hal R0R SP1.
      let x := eval vm_compute in (AddrUS.f_gzclose_w + 88) in change (AddrUS.f_gzclose_w + 88) with x.
      pose proof HB as (_ & HDc0 & _ & HTc0 & HTb0 & HTg0 & _ & HDc & _ & HTc & HTb8 & HTc7 & HTg15).
      pose proof INV as (P1 & CPc & BK0 & LK0 & FP & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & NDd & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      unfold GzCloseM.GZCLOSE_TICKS_S, GzCloseS.GZCLOSE_STACK_S in *.
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0.
      pose proof WH1 as (MW1 & HR1 & HHV1 & (WW1 & WC1) & HIN1).
       
      destruct (comp_run_at g1 d1 WW1) as (x & gh' & es & E1 & L1 & S1 & C1 & EV & T1 & N1 & WR & RR).
      destruct gh' as [t1 sc1 cf1 sy1 e1 l1].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, T1. subst sc1 cf1.
      destruct x as [[r g2] ext']. cbn [fst snd] in WR, RR.
      destruct (SysState.sys_close sy1 e1 (gz_fd g2)) as [[rcl ecl] syl] eqn:SCL.
      destruct (tail_run_all g2 (if r =? -1 then gz_err g2 else ret0) t1 (DState.d_sched32 d1) (DState.d_cfg d1) sy1 e1
                  rcl ecl syl SCL (proj1 WR)) as (lg & TR).
       
      assert (AL1 : DState.d_alloc_n d1 + 8 <= 2 ^ 31) by (revert SP1; destruct (gz_size g1 =? 0); intros; lia).
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof PRE0 as PRE0x.
      destruct PRE0x as ((RH1 & LR1 & ND1 & _ & _ & (_ & ST1 & LOD1 & MI1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & _ & _ & HIDS1)).
      pose proof HIDS1 as (LT1 & _).
      pose proof HIN1 as (NDB1x & HINB1 & HINJ1).
      pose proof (proj1 (NoDup_ListNoDup _) NDB1x) as NDB1.
      assert (INC1 : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
      { intros b Hb. destruct (HINB1 b Hb) as (k & Lk & _).
        destruct (ZHooksD.blk_lookup b (DState.d_blocks d1)) as [e0|] eqn:E0;
          [exact (GzKeepSeqP.lookup_some_in_k _ _ _ E0)| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LR1 Lk E0)]. }
      assert (N8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
      { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
        replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact SP16. }
      assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
      destruct (stk_carve psegsUS m1 lo (bv_unsigned sp) 32 ST1 C32) as [STK32 _].
      change (Z.of_nat 32) with 32 in STK32. replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in STK32 by lia.
      pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m1) as MUN1.
      pose proof (wmono_refl psegsUS m1) as WM1.
      assert (NOGP : forall a, gz_next_in g1 = GpAt a -> 0 < gz_avail_in g1 -> False).
      { intros a Ea Hav. pose proof WW1 as (Hwok & _).
        pose proof Hwok as (_ & _ & _ & _ & _ & _ & _ & _ & H0 & H1).
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ]; [destruct (H0 SZ) as (_ & _ & _ & A0); lia|].
        destruct (H1 NZ) as (_ & _ & [(A0 & _)|(q & Eq & _)] & _); [lia| rewrite Ea in Eq; discriminate Eq]. }
       
      to_evtU. zstep. apply evt_done.
      eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (compx g1) (fun x hk => mw_ck ret0 x hk) d1
                (r, g2, ext') t1 sy1 e1 l1 (gzw_res rcl (if r =? -1 then gz_err g2 else ret0)) t1 syl ecl lg).
      { exact E1. }
      { intros l. exact (TR l). }
      { eapply (OwnKeepW.zliftS_ownkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (compx g1) 8 d1 (gz_blks g1) st1 _ _
                  (r, g2, ext') _ es E1 L1 EV N8 NDB1 INC1 ND1 LT1 ltac:(lia) ltac:(lia)).
        eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (compx g1) 8 d1 (gz_blks g1) st1 _ _
                  (r, g2, ext') _ es E1 L1 EV N8 NDB1 INC1 ND1 LT1 ltac:(lia) ltac:(lia)).
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ].
        - rewrite SZ in SP1, N1. cbn [Z.eqb] in SP1, N1.
          eapply HCOMP0 with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (flush := 4) (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + first [exact WH1 | exact (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep _ _ _ _ _ WH1)].
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
            eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S Tc 32 Dc Tc m1 m1);
              [lia| exact HDc0| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact (P1 Tc HTc0 ltac:(lia))|
               exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN1 WM1)| exact WM1| exact MI1| exact STK32| exact S16|
               rewrite unsigned_lit by lia; reflexivity].
        - replace (gz_size g1 =? 0) with false in SP1, N1 by (symmetry; apply Z.eqb_neq; exact NZ).
          eapply HCOMPB with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (flush := 4) (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + first [exact WH1 | exact (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep _ _ _ _ _ WH1)].
          + exact NZ.
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
            eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S Tb 32 Dc Tb m1 m1);
              [lia| exact HDc0| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact (P1 Tb HTb0 ltac:(lia))|
               exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN1 WM1)| exact WM1| exact MI1| exact STK32| exact S16|
               rewrite unsigned_lit by lia; reflexivity]. }
       
      intros d2 st2 ms2 HQ1 Ean Esc Ecf Edt _.
      destruct HQ1 as ((POST & OKk) & OWk).
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in POST. cbv beta iota in POST.
      destruct POST as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F2 & fc2 & m2 & LBL2
                        & EMS & CPk & BKk & LKk & (HWC2 & BUFK & HSTR & AVL & NXT)).
      subst ms2.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      pose proof (HSTR WH1) as HW2.
      pose proof WR as (WW2 & PK2 & ES2 & EE2).
      assert (TE : t1 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite T1. unfold GzRunFacts.gz_tick_end. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (AM : DState.d_alloc_n d1 <= DState.d_alloc_n d2) by lia.
      assert (BREL : forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b).
      { intros b Hb. apply (Permutation.Permutation_in _ PK2) in Hb.
        exact (kept_freshW es (DState.d_alloc_n d1) (gz_blks g1) b HAN1 ltac:(lia) EV Hb). }
      replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in CPk by lia.
      pose proof (invw_post m1 st1 d1 LBL1 fc1 g1 m2 st2 d2 LBL2 fc2 g2 INV ltac:(lia) CPk BKk LKk OKk OWk HW2 ES2 BREL
                    Esc Ecf AM) as INV2.
      assert (ALT : DState.d_alloc_n d2 + Tg < 2 ^ 31) by (revert SP1 N1; destruct (gz_size g1 =? 0); intros; lia).
      pose proof HW2 as (_ & HR2 & _).
      destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR2)
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1202 & _ & _ & _ & RG2 & _).
      pose proof RG2 as RG2'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG2'.
      destruct RG2' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER20 & ER21) & _).
       
      to_evtU. zstep. zstep.
      destruct RR as [-> | ->].
      -  
        first [br_t BRc | br_f BRc].
        apply evt_done.
        exact (gzw_base m2 st2 d2 LBL2 fc2 g2 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ret0
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2 Hp Hal R0R ALT).
      -  
        first [br_t BRc | br_f BRc].
        zstep.
        rewrite (sx32_small (gz_err g2) ltac:(lia)).
        apply evt_done.
        exact (gzw_base m2 st2 d2 LBL2 fc2 g2 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (gz_err g2)
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2 Hp Hal ltac:(lia) ALT).
    Qed.

    

    Lemma gzw_compE8 : forall m1 st1 d1 LBL1 fc1 g1 (ret0 : Z) (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (ra1 t01 t11 t21 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 : word) (F1 : bvmap 5 word),
      INVW m1 st1 d1 LBL1 fc1 g1 -> 0 < p -> p < 2 ^ 64 -> p mod 8 = 0 -> - 2 ^ 31 <= ret0 < 2 ^ 31 ->
      DState.d_alloc_n d1 - DState.d_alloc_n d <= (if gz_size g1 =? 0 then 7 else 8) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => ZIface.sbind (compx g1 hk) (fun x => mw_ck ret0 x hk)) d1) st1
        (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t01 t11 t21 (Z_to_bv 64 p) (Z_to_bv 64 ret0)
                 (Z_to_bv 64 p) (Z_to_bv 64 4) a21 a31 a41 a51 a61 a71 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t31 t41 t51 t61)
            F1 (Z_to_bv 64 (AddrUS.f_gzclose_w + 232)) fc1 None m1 (seg_rom psegsUS)).
    Proof.
      intros m1 st1 d1 LBL1 fc1 g1 ret0 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        ra1 t01 t11 t21 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 F1 INV Hp HpW Hal R0R SP1.
      let x := eval vm_compute in (AddrUS.f_gzclose_w + 232) in change (AddrUS.f_gzclose_w + 232) with x.
      pose proof HB as (_ & HDc0 & _ & HTc0 & HTb0 & HTg0 & _ & HDc & _ & HTc & HTb8 & HTc7 & HTg15).
      pose proof INV as (P1 & CPc & BK0 & LK0 & FP & FR & AN & WH1 & ES1 & OK0 & OW0 & BR0).
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & NDd & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      unfold GzCloseM.GZCLOSE_TICKS_S, GzCloseS.GZCLOSE_STACK_S in *.
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0.
      pose proof WH1 as (MW1 & HR1 & HHV1 & (WW1 & WC1) & HIN1).
       
      destruct (comp_run_at g1 d1 WW1) as (x & gh' & es & E1 & L1 & S1 & C1 & EV & T1 & N1 & WR & RR).
      destruct gh' as [t1 sc1 cf1 sy1 e1 l1].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, T1. subst sc1 cf1.
      destruct x as [[r g2] ext']. cbn [fst snd] in WR, RR.
      destruct (SysState.sys_close sy1 e1 (gz_fd g2)) as [[rcl ecl] syl] eqn:SCL.
      destruct (tail_run_all g2 (if r =? -1 then gz_err g2 else ret0) t1 (DState.d_sched32 d1) (DState.d_cfg d1) sy1 e1
                  rcl ecl syl SCL (proj1 WR)) as (lg & TR).
       
      assert (AL1 : DState.d_alloc_n d1 + 8 <= 2 ^ 31) by (revert SP1; destruct (gz_size g1 =? 0); intros; lia).
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof PRE0 as PRE0x.
      destruct PRE0x as ((RH1 & LR1 & ND1 & _ & _ & (_ & ST1 & LOD1 & MI1 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAN1 & _ & _ & HIDS1)).
      pose proof HIDS1 as (LT1 & _).
      pose proof HIN1 as (NDB1x & HINB1 & HINJ1).
      pose proof (proj1 (NoDup_ListNoDup _) NDB1x) as NDB1.
      assert (INC1 : incl (gz_blks g1) (map fst (DState.d_blocks d1))).
      { intros b Hb. destruct (HINB1 b Hb) as (k & Lk & _).
        destruct (ZHooksD.blk_lookup b (DState.d_blocks d1)) as [e0|] eqn:E0;
          [exact (GzKeepSeqP.lookup_some_in_k _ _ _ E0)| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LR1 Lk E0)]. }
      assert (N8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
      { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
        replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact SP16. }
      assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
      destruct (stk_carve psegsUS m1 lo (bv_unsigned sp) 32 ST1 C32) as [STK32 _].
      change (Z.of_nat 32) with 32 in STK32. replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in STK32 by lia.
      pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m1) as MUN1.
      pose proof (wmono_refl psegsUS m1) as WM1.
      assert (NOGP : forall a, gz_next_in g1 = GpAt a -> 0 < gz_avail_in g1 -> False).
      { intros a Ea Hav. pose proof WW1 as (Hwok & _).
        pose proof Hwok as (_ & _ & _ & _ & _ & _ & _ & _ & H0 & H1).
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ]; [destruct (H0 SZ) as (_ & _ & _ & A0); lia|].
        destruct (H1 NZ) as (_ & _ & [(A0 & _)|(q & Eq & _)] & _); [lia| rewrite Ea in Eq; discriminate Eq]. }
       
      to_evtU. zstep. apply evt_done.
      eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (compx g1) (fun x hk => mw_ck ret0 x hk) d1
                (r, g2, ext') t1 sy1 e1 l1 (gzw_res rcl (if r =? -1 then gz_err g2 else ret0)) t1 syl ecl lg).
      { exact E1. }
      { intros l. exact (TR l). }
      { eapply (OwnKeepW.zliftS_ownkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (compx g1) 8 d1 (gz_blks g1) st1 _ _
                  (r, g2, ext') _ es E1 L1 EV N8 NDB1 INC1 ND1 LT1 ltac:(lia) ltac:(lia)).
        eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (compx g1) 8 d1 (gz_blks g1) st1 _ _
                  (r, g2, ext') _ es E1 L1 EV N8 NDB1 INC1 ND1 LT1 ltac:(lia) ltac:(lia)).
        destruct (Z.eq_dec (gz_size g1) 0) as [SZ|NZ].
        - rewrite SZ in SP1, N1. cbn [Z.eqb] in SP1, N1.
          eapply HCOMP0 with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (flush := 4) (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + first [exact WH1 | exact (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep _ _ _ _ _ WH1)].
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
            eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S Tc 32 Dc Tc m1 m1);
              [lia| exact HDc0| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact (P1 Tc HTc0 ltac:(lia))|
               exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN1 WM1)| exact WM1| exact MI1| exact STK32| exact S16|
               rewrite unsigned_lit by lia; reflexivity].
        - replace (gz_size g1 =? 0) with false in SP1, N1 by (symmetry; apply Z.eqb_neq; exact NZ).
          eapply HCOMPB with (LB := LB) (LBL := LBL1) (lo := lo) (B := B) (flush := 4) (ext := []).
          + rewrite unsigned_lit by lia. reflexivity.
          + reflexivity.
          + lia.
          + first [exact WH1 | exact (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep _ _ _ _ _ WH1)].
          + exact NZ.
          + intros a Ea Hav. exfalso. exact (NOGP a Ea Hav).
          + intros _. reflexivity.
          + replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
            eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S Tb 32 Dc Tb m1 m1);
              [lia| exact HDc0| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact (P1 Tb HTb0 ltac:(lia))|
               exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN1 WM1)| exact WM1| exact MI1| exact STK32| exact S16|
               rewrite unsigned_lit by lia; reflexivity]. }
       
      intros d2 st2 ms2 HQ1 Ean Esc Ecf Edt _.
      destruct HQ1 as ((POST & OKk) & OWk).
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in POST. cbv beta iota in POST.
      destruct POST as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F2 & fc2 & m2 & LBL2
                        & EMS & CPk & BKk & LKk & (HWC2 & BUFK & HSTR & AVL & NXT)).
      subst ms2.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      pose proof (HSTR WH1) as HW2.
      pose proof WR as (WW2 & PK2 & ES2 & EE2).
      assert (TE : t1 = DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite T1. unfold GzRunFacts.gz_tick_end. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (AM : DState.d_alloc_n d1 <= DState.d_alloc_n d2) by lia.
      assert (BREL : forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b).
      { intros b Hb. apply (Permutation.Permutation_in _ PK2) in Hb.
        exact (kept_freshW es (DState.d_alloc_n d1) (gz_blks g1) b HAN1 ltac:(lia) EV Hb). }
      replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in CPk by lia.
      pose proof (invw_post m1 st1 d1 LBL1 fc1 g1 m2 st2 d2 LBL2 fc2 g2 INV ltac:(lia) CPk BKk LKk OKk OWk HW2 ES2 BREL
                    Esc Ecf AM) as INV2.
      assert (ALT : DState.d_alloc_n d2 + Tg < 2 ^ 31) by (revert SP1 N1; destruct (gz_size g1 =? 0); intros; lia).
      pose proof HW2 as (_ & HR2 & _).
      destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR2)
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1202 & _ & _ & _ & RG2 & _).
      pose proof RG2 as RG2'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG2'.
      destruct RG2' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER20 & ER21) & _).
       
      to_evtU. zstep. zstep.
      destruct RR as [-> | ->].
      -  
        first [br_t BRc | br_f BRc].
        apply evt_done.
        exact (gzw_base m2 st2 d2 LBL2 fc2 g2 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ret0
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2 Hp Hal R0R ALT).
      -  
        first [br_t BRc | br_f BRc].
        zstep. zstep.
        rewrite (sx32_small (gz_err g2) ltac:(lia)).
        apply evt_done.
        exact (gzw_base m2 st2 d2 LBL2 fc2 g2 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (gz_err g2)
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV2 Hp Hal ltac:(lia) ALT).
    Qed.

    

    Lemma gzw_zero40 : forall (m0 : mem) (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
        (ra1 t01 t11 t21 s1x a11 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 : word) (F1 : bvmap 5 word),
      INVW m0 st d LBL fc g -> 0 < p -> p < 2 ^ 64 -> p mod 8 = 0 -> 0 < gz_skip g ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => ZIface.sbind (zerom g hk) (fun rz => mw_zk rz hk)) d) st
        (GzCloseS.gzclose_post_s psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo m (GzCloseS.gzc_L bmapS d LBL) p g B)
        (MS (mkR ra1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t01 t11 t21 (Z_to_bv 64 p) s1x
                 (Z_to_bv 64 p) a11 a21 a31 a41 a51 a61 a71 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t31 t41 t51 t61)
            F1 (Z_to_bv 64 (AddrUS.f_gzclose_w + 64)) fc None m0 (seg_rom psegsUS)).
    Proof.
      intros m0 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra1 t01 t11 t21 s1x a11 a21 a31 a41 a51 a61 a71 t31 t41 t51 t61 F1
        INV Hp HpW Hal SKP.
      let x := eval vm_compute in (AddrUS.f_gzclose_w + 64) in change (AddrUS.f_gzclose_w + 64) with x.
      pose proof HB as (HDz0 & HDc0 & HTz0 & HTc0 & HTb0 & HTg0 & HDz & HDc & HTz & HTc & HTb8 & HTc7 & HTg15).
      pose proof INV as (P1 & CPc & BK0 & LK0 & FP & FR & AN & WH0 & ES0 & OK0 & OW0 & BR0).
      pose proof CP as CPx.
      destruct CPx as ((HRH & LREL & NDd & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) &
                       (HTP & SP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS)).
      unfold GzCloseM.GZCLOSE_TICKS_S, GzCloseS.GZCLOSE_STACK_S in *.
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as HA0.
      pose proof WH0 as (MW0 & HR0 & HHV0 & (WW0 & WC0) & HIN0).
       
      destruct (zero_fine_r g WW0 SKP (ZHooksS.gs0 d)) as ([r g1] & gh1 & es & E1 & L1 & S1 & C1 & EV & T1 & N1 & _ & _ & (WR & RR)).
      cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, EV, T1.
      rewrite app_nil_r in L1.
      destruct gh1 as [t1 sc1 cf1 sy1 e1 l1].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in L1, S1, C1, T1. subst sc1 cf1.
      cbn [fst snd] in WR, RR, N1.
      pose proof WR as (W1 & PK1 & ES1 & EE1). cbn [snd] in W1, PK1, ES1, EE1.
      destruct (comp_x_full_r g1 4 W1 ltac:(lia) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 []))
        as ([[c g2] ext] & gh2 & es2 & Ec & Lc & Sc & Cc & _ & _ & _ & _ & _ & (WRc & RRc)).
      destruct gh2 as [t2 sc2 cf2 sy2 e2 l2].
      cbn [ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg] in Lc, Sc, Cc. subst sc2 cf2. rewrite app_nil_r in Lc.
      cbn [fst snd] in WRc.
      destruct (SysState.sys_close sy2 e2 (gz_fd g2)) as [[rcl ecl] syl] eqn:SCL.
      destruct (tail_run_all g2 (if c =? -1 then gz_err g2 else (if r =? -1 then gz_err g1 else 0)) t2
                  (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 rcl ecl syl SCL (proj1 WRc)) as (lg & TR).
      assert (E2l : forall l, mw_zk (r, g1) HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
                = Prog.MRet (gzw_res rcl (if c =? -1 then gz_err g2 else (if r =? -1 then gz_err g1 else 0)),
                             ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) syl ecl ((lg ++ l2) ++ l))).
      { intros l.
        pose proof (GzWriteRunPf.lfr_comp_x ZHooksD.G0 g1 [] 4 _ _ _ Ec l) as Ecl.
        unfold GzRunFacts.gs_app, ZHooksS.gs_with in Ecl.
        cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in Ecl.
        rewrite (mw_zk_eq (r, g1) _ (c, g2, ext) _ Ecl).
        unfold mw_ck, mw_tail. cbn [fst snd].
        rewrite (TR (l2 ++ l)). rewrite app_assoc. reflexivity. }
       
      pose proof (P1 0 ltac:(lia) ltac:(lia)) as PRE0.
      pose proof PRE0 as PRE0x.
      destruct PRE0x as ((RH0 & LR0 & ND0 & _ & _ & (_ & ST0 & LOD0 & MI0 & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HAN0 & _ & _ & HIDS0)).
      pose proof HIDS0 as (LT0 & _).
      pose proof HIN0 as (NDB0x & HINB0 & HINJ0).
      pose proof (proj1 (NoDup_ListNoDup _) NDB0x) as NDB0.
      assert (INC0 : incl (gz_blks g) (map fst (DState.d_blocks d))).
      { intros b Hb. destruct (HINB0 b Hb) as (k & Lk & _).
        destruct (ZHooksD.blk_lookup b (DState.d_blocks d)) as [e0|] eqn:E0;
          [exact (GzKeepSeqP.lookup_some_in_k _ _ _ E0)| exfalso; exact (GZ_BMAP_LOOKUP _ _ _ _ LR0 Lk E0)]. }
      assert (N8 : Z.of_nat (GzRunS.gz_ntick es) <= 8) by (revert N1; destruct (gz_size g1 =? 0); intros; lia).
      assert (S16 : (bv_unsigned sp - 32) mod 16 = 0).
      { rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
        replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact SP16. }
      assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; lia).
      destruct (stk_carve psegsUS m0 lo (bv_unsigned sp) 32 ST0 C32) as [STK32 _].
      change (Z.of_nat 32) with 32 in STK32. replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in STK32 by lia.
      pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m0) as MUN0.
      pose proof (wmono_refl psegsUS m0) as WM0.
       
      to_evtU. zstep. apply evt_done.
      eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (zerom g) (fun rz hk => mw_zk rz hk) d
                (r, g1) t1 sy1 e1 l1 _ t2 syl ecl (lg ++ l2)).
      { exact E1. }
      { intros l. exact (E2l l). }
      { eapply (OwnKeepW.zliftS_ownkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (zerom g) 8 d (gz_blks g) st _ _
                  (r, g1) _ es E1 L1 EV N8 NDB0 INC0 ND0 LT0 ltac:(lia) ltac:(lia)).
        eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 (zerom g) 8 d (gz_blks g) st _ _
                  (r, g1) _ es E1 L1 EV N8 NDB0 INC0 ND0 LT0 ltac:(lia) ltac:(lia)).
        eapply HZERO with (LB := LB) (LBL := LBL) (lo := lo) (B := B).
        - rewrite unsigned_lit by lia. reflexivity.
        - exact WH0.
        - exact SKP.
        - replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) by lia.
          eapply (cpre_lower GzCloseS.GZCLOSE_STACK_S Tz 32 Dz Tz m0 m0);
            [lia| exact HDz0| unfold GzCloseS.GZCLOSE_STACK_S; lia| lia| exact (P1 Tz HTz0 ltac:(lia))|
             exact (fun x _ => eq_refl)| exact (magree1 _ _ _ _ MUN0 WM0)| exact WM0| exact MI0| exact STK32| exact S16|
             rewrite unsigned_lit by lia; reflexivity]. }
       
      intros d1 st1 ms1 HQ1 Ean Esc Ecf Edt _.
      destruct HQ1 as ((POST & OKk) & OWk).
      unfold GzWriteS.gz_w_post in POST. cbv beta iota in POST.
      destruct POST as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & F2 & fc2 & m2 & LBL2
                        & EMS & CPk & BKk & LKk & HW2).
      subst ms1.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      assert (TE : t1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite T1. unfold GzRunFacts.gz_tick_end. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1) by lia.
      assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. apply (Permutation.Permutation_in _ PK1) in Hb.
        exact (kept_freshW es (DState.d_alloc_n d) (gz_blks g) b HAN0 ltac:(lia) EV Hb). }
      replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in CPk by lia.
      pose proof (invw_post m0 st d LBL fc g m2 st1 d1 LBL2 fc2 g1 INV ltac:(lia) CPk BKk LKk OKk OWk HW2 ES1 BREL
                    Esc Ecf AM) as INV1.
      assert (SP1 : DState.d_alloc_n d1 - DState.d_alloc_n d <= (if gz_size g1 =? 0 then 7 else 8)) by
        (revert N1; destruct (gz_size g1 =? 0); intros; lia).
       
      assert (GS1 : ZHooksS.gs0 d1 = ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 []).
      { unfold ZHooksS.gs0. rewrite Ean, Esc, Ecf, Edt. reflexivity. }
      pose proof HW2 as (_ & HR2 & _).
      destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR2)
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C1202 & _ & _ & _ & RG2 & _).
      pose proof RG2 as RG2'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG2'.
      destruct RG2' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ER10 & ER11) & _).
       
      to_evtU. zstep. zstep.
      destruct RR as [-> | ->].
      -  
        first [br_t BRz | br_f BRz].
        zstep. zstep. zstep.
        apply evt_done.
        apply (zliftS_run_eq _ (fun hk => ZIface.sbind (compx g1 hk) (fun x => mw_ck 0 x hk))).
        { cbv beta. rewrite GS1.
          rewrite (mw_zk_eq (0, g1) _ (c, g2, ext) _ Ec). rewrite (mw_ck_form g1 0 _ (c, g2, ext) _ Ec). reflexivity. }
        exact (gzw_comp58 m2 st1 d1 LBL2 fc2 g1 0 gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1 Hp HpW Hal ltac:(lia) SP1).
      -  
        first [br_t BRz | br_f BRz].
        zstep.
        rewrite (sx32_small (gz_err g1) ltac:(lia)).
        zstep. zstep.
        apply evt_done.
        apply (zliftS_run_eq _ (fun hk => ZIface.sbind (compx g1 hk) (fun x => mw_ck (gz_err g1) x hk))).
        { cbv beta. rewrite GS1.
          rewrite (mw_zk_eq (-1, g1) _ (c, g2, ext) _ Ec). rewrite (mw_ck_form g1 (gz_err g1) _ (c, g2, ext) _ Ec).
          reflexivity. }
        exact (gzw_compE8 m2 st1 d1 LBL2 fc2 g1 (gz_err g1) gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ INV1 Hp HpW Hal ltac:(lia) SP1).
    Qed.
  End HeadInv.

  Theorem gzclose_w_walkU :
    @GzCloseSU.gzclose_w_spec_sU_stmt rc psegsUS AddrUS.d_fabsent AddrUS.f_gzclose_w RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep gz_rhinv.
  Proof.
    unfold GzCloseSU.gzclose_w_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha0 [Hp Hal] MW PRE.
    pose proof (GzCloseLeafPfU.word_range a0 p Ha0) as PR. pose proof (GzCloseLeafPfU.word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (CP & (HR & _ & HWI) & HIN).
    destruct (HWI MW) as (HAVE & WHI).
    destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR)
      as (pa & ma & ia & oa & CMD & CFD & CPA & CSZ & CIA & COA & C120 & C128 & REST & BSELF & RG & AP & BF).
    destruct (gzrep_wfieldsU _ _ _ _ _ _ HR) as (CDI & CSK).
    rewrite MW in CMD. unfold GZ_WRITE in CMD.
     
    pose proof CP as CP'. destruct CP' as ((HRH & _ & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & _).
    assert (SB : p + 248 <= ATOP).
    { destruct BSELF as (k0 & Lk0 & Ak0 & Sk0).
      destruct HIN as (_ & HINB & _). destruct (HINB (gz_self g) (or_introl eq_refl)) as (k1 & Lk1 & Ik1).
      rewrite Lk0 in Lk1. injection Lk1 as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k0 HRH (in_or_app _ _ _ (or_intror Ik1))) as (_ & _ & BL). lia. }
     
    assert (C32 : lo <= bv_unsigned sp - Z.of_nat 32) by (change (Z.of_nat 32) with 32; unfold GzCloseS.GZCLOSE_STACK_S in *; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 32 ST C32) as [ST32 (junk & FRJ)].
    change (Z.of_nat 32) with 32 in ST32, FRJ.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in ST32, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned sp + -32) [] 32 junk [] [8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    to_evtU.
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. br_f Br.
     
    zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
     
    zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_f Bm.
     
    zstep.
    pose proof RG as RG'. unfold gz_ranges, gz_u32, gz_s32, gz_s64 in RG'.
    destruct RG' as (_ & _ & _ & (FD0 & FD1) & (SZ0 & SZ1) & _ & (DI0 & DI1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & (SK0 & SK1) & (ER0 & ER1) & _).
     
    assert (WH : GzWriteS.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g)
      by exact (conj MW (conj HR (conj HAVE (conj WHI HIN)))).
    pose proof WHI as (WW & _).
    replace (bv_unsigned sp + -32) with (bv_unsigned sp - 32) in FR by lia.
    pose proof (invw_init m st d LB LBL p g ra sp tp fc lo B s0 s1 (firstn 8 junk) CP WH m0 MUN WM MI ST FR) as INV0.
     
    zstep.
    destruct (Z.eq_dec (gz_skip g) 0) as [SKZ|SKN].
    -  
      first [br_t BS | br_f BS].
      zstep. zstep. zstep.
      apply evt_done.
      destruct (comp_run_at g d WW) as (x & gh' & es & Ec & _).
      unfold GzCloseS.gzclose_w_z.
      apply (zliftS_run_eq _ (fun hk => ZIface.sbind (compx g hk) (fun x => mw_ck 0 x hk))).
      { cbv beta. rewrite (mw_skip0_eq g _ x gh' SKZ Ec). rewrite (mw_skip0_form g _ x gh' Ec). reflexivity. }
      exact (gzw_comp58 m st d LB LBL p g ra sp tp fc lo B s0 s1 (firstn 8 junk) CP WH m0 st d LBL fc g 0
               gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               INV0 Hp ltac:(lia) Hal ltac:(lia) ltac:(destruct (gz_size g =? 0); lia)).
    -  
      pose proof WW as ((_ & _ & _ & _ & SKGE & _) & _).
      assert (SKP : 0 < gz_skip g) by lia.
      first [br_t BS | br_f BS].
      zstep.
      apply evt_done.
      destruct (zero_fine_r g WW SKP (ZHooksS.gs0 d)) as (rz & gh1 & es & Ez & _).
      unfold GzCloseS.gzclose_w_z.
      apply (zliftS_run_eq _ (fun hk => ZIface.sbind (zerom g hk) (fun rz => mw_zk rz hk))).
      { cbv beta. rewrite (mw_skip1_eq g _ rz gh1 SKN Ez). rewrite (mw_skip1_form g _ rz gh1 Ez). reflexivity. }
      exact (gzw_zero40 m st d LB LBL p g ra sp tp fc lo B s0 s1 (firstn 8 junk) CP WH m0
               gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               INV0 Hp ltac:(lia) Hal SKP).
  Qed.
End GzCloseWWalk.
