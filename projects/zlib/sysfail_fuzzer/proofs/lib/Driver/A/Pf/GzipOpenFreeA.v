(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Tac Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA LibBlkMapKeepA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA ArmStmtSA GzOpenSA GzDpostSeqA
  GzFreeStepSA GzFreeListSA GzFreeRouteKitA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Release.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSA.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
#[local] Abbreviation removed d b := (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))).

Definition model {V : Type} b (v : V) := ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk => ZIface.sbind (ZHooksS.gh_free hk b) (fun _ => ZIface.sret v)).

Definition outcome {V : Type} (v : V) b D site frame cells sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    F fc L R m d lb lbl fk lo B addr n result st' R' ms' :=
  let q := bv_unsigned sp-frame in let d' := removed d b in let lbl' := LibBlkMapA.lremA b (DState.d_blocks d) lbl in
  result=(v,d') /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms'=MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz site)) fc None m' (seg_rom psegsAS)
    /\ post D sp tp L R lb lbl fk (fun x => addr<=x<addr+n) lo m st' d' m' lbl' fc B R'
    /\ rw_cells psegsAS m' q cells.

Lemma release {V : Type} (v : V) b D T site frame cells ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L R m st d lb lbl fk lo B pid addr n :
  let q := bv_unsigned sp-frame in
  0<=frame -> frame mod 16=0 -> frame+ABase.AFREE_STACK<=D -> Z.of_nat (cells_size cells)=frame ->
  4096<=site<2^47 -> site<>ABase.AFREE_PC -> In [ABase.AFREE_PC;site] (ABase.al_U L) ->
  bv_unsigned s0<=q -> pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  LibBlkMapA.bmapA (DState.d_blocks d) lbl b=Some (pid,addr,n) ->
  rw_cells psegsAS m q cells ->
  ImplA.implMDA R (model b v d) st
    (outcome v b D site frame cells sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m d lb lbl fk lo B addr n)
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz addr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) F (wz ABase.AFREE_SYM) fc None m (seg_rom psegsAS)).
Proof.
  intros q framepos frame_align deep length retbound ret_other row unwind entry listed saved.
  pose proof entry as [(heap & rel & unique & _ & spB & sys & _ & _ & floor & inv & _ & _ & _ & _ & fp & _)
    (thread & spalign & _ & _ & B47 & _ & _ & _ & _ & _ & _ & ceiling & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  destruct fp as (stackrange & _). pose proof (@ATOP_lo rc) as high.
  unfold GzCallA.GZA_PAGE in floor.
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,ABase.AFREE_STACK in *;lia).
  assert (wordsite : bv_unsigned (wz site)=site) by (apply unsigned_lit;lia).
  assert (live : In (ABase.HB pid addr n) (GzCallA.gz_blocksA lb lbl fk)).
  { change (ABase.HB pid addr n) with (GzCallA.to_ablockS (pid,addr,n)).
    unfold GzCallA.gz_blocksA. apply in_or_app;left;apply in_map;apply in_or_app;right.
    exact (LibBlkMapA.bmapA_In _ _ _ _ listed). }
  pose proof (GzFreeListSA.lb_remove_lremS _ _ b (pid,addr,n) lb fk rel listed (H.AI_hb_ids AI _ _ _ _ _ heap)) as remove_list.
  set (exitg := ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
    (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
  assert (value_exit : ZliftSKitP.zexit exitg (removed d b)=removed d b).
  { unfold exitg,ZliftSKitP.zexit. destruct d;cbn. match goal with |- context [DslZlibS.zt_set_sys ?t _] => destruct t end;reflexivity. }
  unfold model. apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R V ZHooksD.G0
    (fun hk => ZIface.sbind (ZHooksS.gh_free hk b) (fun _=>ZIface.sret v)) d v exitg st _ _ eq_refl)).
  change (rev (ZHooksS.gs_log exitg)) with [ZHooksD.ZF b].
  eapply (GzFreeStepSA.gz_free_stepA AI resv L R _ _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    F fc m st d (GzCallA.gz_blocksA lb lbl fk) b pid n addr n lo []).
  - exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ rel listed).
  - exact heap.
  - exact live.
  - exact inv.
  - rewrite wordq. apply (proj1 (stk_split _ _ lo q _ stack ltac:(unfold q,ABase.AFREE_STACK in *;lia))).
  - exact floor.
  - rewrite wordq. unfold q;lia.
  - exact thread.
  - reflexivity.
  - rewrite wordq. unfold q;lia.
  - rewrite wordq;exact unwind.
  - rewrite wordsite;exact row.
  - exact stackrange.
  - rewrite wordsite;lia.
  - rewrite wordsite;exact ret_other.
  - rewrite wordq;unfold q;Z.div_mod_to_equations;lia.
  - intros st' R' u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 m' fpk same inv' bottom pres heap'.
    rewrite wordq in bottom,pres.
    change (fst (fst (pid,addr,n))) with pid in remove_list. rewrite remove_list in heap'.
    assert (save' : rw_cells psegsAS m' q cells).
    { eapply (DrvAgree.rw_cells_magree psegsAS (fun x=>q<=x<bv_unsigned sp)); [|exact saved|unfold q;lia].
      intros x range inside. apply pres; [exact range|left;lia]. }
    assert (stack' : stk psegsAS m' lo (bv_unsigned sp)).
    { eapply stk_merge with (mid:=q); [exact bottom| |unfold q,ABase.AFREE_STACK in *;lia].
      replace (bv_unsigned sp) with (q+Z.of_nat (cells_size cells)) by (unfold q;lia). exact (stk_of_rw_cells _ _ _ _ save'). }
    lazymatch goal with |- ImplA.implMDA _ _ _ _ ?ms => change (evtF psegsAS R' (outcome v b D site frame cells sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        F fc L R m d lb lbl fk lo B addr n (v,ZliftSKitP.zexit exitg (removed d b)) st' R') ms) end.
    rewrite value_exit. apply evtF_done. split; [reflexivity|].
    exists u0,u1,u2,c0,c1,c2,c3,c4,c5,c6,c7,u3,u4,u5,u6,m'. split; [reflexivity|]. split; [|exact save'].
    eapply (GzFreeRouteKitA.gz_free_callpostA AI (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA
      ArmStmtSA.atraces_okA (fun L=>H.aresv_ok L resv)) with (T:=T) (K:=frame) (W1:=[]) (W3:=[])
        (m2:=m) (m3:=m') (pm:=pid) (ma:=addr) (nm:=n) (ra:=ra) (st:=st).
    all: first [exact C.gzc_sys_pre_lawA|exact C.gzc_errno_cell_lawA|exact (C.gzc_aheap_below_lawA AI)|
      exact (C.gzc_aheap_wrA AI)|exact (C.gzc_rauxv_wrA AI)|exact (C.gzc_sched_wrA AI)|exact (C.gzc_sys_wrA AI)|
      exact (C.gzc_errno_wrA AI)|exact (C.gzc_rt_wrA AI)|exact (C.gzc_glob_wrA AI)|exact (C.gzc_stksh_wrA AI)|
      exact (C.gzc_apres_wr_lawA AI)|exact (C.gzc_rauxv_keepA AI)|exact (C.gzc_sched_keepA AI)|exact (C.gzc_sys_keepA AI)|
      exact (C.gzc_errno_keepA AI)|exact (C.gzc_rt_heapA AI)|exact (C.gzc_glob_keepA AI)|exact (C.gzc_stksh_keepA AI)|
      exact (C.gzc_apres_transA AI)|exact (C.gzc_apres_monoA AI)|exact (C.gzc_apres_dropA AI)|exact (C.gzc_apres_of_presA AI)|
      exact C.gzc_sched_blocksA|exact entry|exact listed|exact pres|eassumption|apply munch_refl|apply wmono_refl|
      solve [constructor]|tauto|solve [unfold ABase.AFREE_STACK in *;lia]|idtac].
    all: first [apply C.gzc_rauxv_keepA|apply C.gzc_sched_keepA|apply C.gzc_sys_keepA|
      apply C.gzc_errno_keepA|apply C.gzc_rt_heapA|apply C.gzc_glob_keepA].
    all: first [exact AInstanceFSA.AI_SA_tp16 |exact GlobalShadowA.gs_frame_AI_SA|
      solve [rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]|
      solve [rewrite AInstanceFSA.AI_SA_aci;split;apply AciRowsSA.covb_ok;vm_compute;reflexivity]].
Qed.
End Release.
