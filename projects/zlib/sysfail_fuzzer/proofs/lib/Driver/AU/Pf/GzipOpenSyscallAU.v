(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst AddrEval Tac Walk Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzDpostSeqAU TrampSysStmtSAU TrampSysStmt2SAU F_tramp_sys_open ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenSystemAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Local Open Scope Z_scope.
Module Sys := TrampSysStmt2SAU.
Module P := TrampSysStmt.
Module U := GzOpenWalkU.
Module System := GzipOpenSystemAU.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
#[local] Abbreviation wz := (Z_to_bv 64).
Section Syscall.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).




#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation changed d sy en := (DState.sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy) en)).
#[local] Abbreviation open_depth := Sys.OPEN_DEPTH_A.

Definition returned D site sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d lb lbl fk lo B
    (run : Z*Z*SysState.sysS) (v : Z*DSA) st' R' ms :=
  let '(r,en,sy):=run in let q:=bv_unsigned sp-176 in
  v=(r,changed d sy en) /\ st'=st /\ R'=R /\
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 mx,
    ms=MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc (wz site)) fc None mx (seg_rom psegsAUS) /\
    (forall cs, rw_cells psegsAUS m q cs -> rw_cells psegsAUS mx q cs) /\
    post D sp tp L R lb lbl fk (fun _=>False) lo m st (changed d sy en) mx lbl fc B R.

Lemma lift R (op : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Z) (d : DSA) st Q ms r en sy :
  op (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (r,ZHooksS.mkGS (DState.d_alloc_n d)
    (DState.d_sched32 d) (DState.d_cfg d) sy en []) ->
  evtF psegsAUS R (Q (r,changed d sy en) st R) ms ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 op d) st Q ms.
Proof.
  intros run walk. apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD resv) ModelA.afreeD R Z
    ZHooksD.G0 op d r _ st Q ms run)).
  change (evtF psegsAUS R (Q (r,DState.sd_alloc_n (changed d sy en) (DState.d_alloc_n d)) st R) ms).
  destruct d;exact walk.
Qed.

Lemma open_file D T L R st d lb lbl fk ra sp tp fc lo B m path gm site gp
    t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F :
  let q:=bv_unsigned sp-176 in let sy:=DslZlibS.zt_sys (DState.d_t d) in let en:=DslZlibS.zt_errno (DState.d_t d) in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> 176+open_depth<=D -> 0<=T -> 0<=site<2^47 -> site mod 2=0 ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>ZHooksS.gh_open hk path (GzStateS.gz_oflag gm) GzStateS.GZ_OPEN_PERM) d) st
    (returned D site sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d lb lbl fk lo B
      (SysState.sys_open sy en (GzStateS.gz_oflag gm)))
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 a0 (wz (GzStateS.gz_oflag gm)) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_tramp_sys_open) fc None m (seg_rom psegsAUS)).
Proof.
  intros q sy en entry depth ticks bound even.
  pose proof entry as [(_ & _ & _ & _ & sb & sy_pre & _ & _ & floor & _) (thread & _ & _ & _ & B47 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy_pre) as (_ & whole & room).
  pose proof (@ATOP_lo rc) as high. unfold GzCallAU.GZA_PAGE in floor.
  change open_depth with 4192 in *.
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  destruct (SysState.sys_open sy en (GzStateS.gz_oflag gm)) as [[r er] sy'] eqn:model.
  destruct (SysState.sys_open sy (bv_unsigned (wz en)) (GzStateS.gz_oflag gm)) as [[ret errno] system'] eqn:physical.
  destruct (U.sys_open_e _ _ _ _ _ _ _ _ _ _ physical model) as [-> [-> er_eq]].
  eapply lift with (r:=r) (en:=er) (sy:=sy').
  - cbn [ZHooksS.hooksS ZHooksS.gh_open]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log].
    now rewrite model.
  - pose proof (System.inside resv D T open_depth L R st d lb lbl fk lo B ra sp tp fc m site depth ltac:(apply Z.ltb_lt;reflexivity)
      ticks bound even entry) as inner.
    pose proof inner as [(_ & _ & _ & _ & _ & sys_pre & errno_pre & _ & _ & _ & _ & _ & zero & _) _].
    destruct (System.interceptor resv open_depth 0 L R st d lb lbl fk lo B (wz site) (wz q) tp fc m
      ltac:(apply Z.ltb_lt;reflexivity) inner) as (icpt & image & stack & er_rng & amem).
    pose proof (F_tramp_sys_open.tramp_sys_openSAU_spec rc R (wz site) (wz q) gp tp t0 t1 t2 s0 s1 a0 _ a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sy (wz en) (GzStateS.gz_oflag gm) lo sys_pre errno_pre
      eq_refl (U.oflag_range gm) icpt amem image stack er_rng) as call.
    rewrite physical in call. eapply evtF_mono; [exact call|].
    intros ms' (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & mx
      & -> & changes & wm & inv & stack' & zero' & sys' & err').
    pose proof (System.strip_shadow (wz q) open_depth tp m mx ltac:(rewrite wordq;change (0<=q-4192);unfold q;lia)
      ltac:(apply Z.ltb_lt;reflexivity) ltac:(rewrite wordq;unfold q;lia) zero zero' changes) as writes.
    rewrite wordq in writes,stack'.
    assert (off : forall k, disjoint_from [(q-open_depth,q);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);
        P.errno_ivl tp] q k).
    { intros k. cbn [disjoint_from]. rewrite thread.
      let a:=eval vm_compute in (P.SYS_END AddrAUS.d_fabsent) in change (P.SYS_END AddrAUS.d_fabsent) with a.
      let x:=eval vm_compute in (P.errno_ivl (wz C.gzc_RATPA)) in change (P.errno_ivl (wz C.gzc_RATPA)) with x.
      cbv iota;unfold q;lia. }
    assert (whole' : stk psegsAUS mx lo (bv_unsigned sp)).
    { eapply stk_merge; [exact stack'| |unfold q;lia]. eapply stk_transport_disjoint; [|exact writes|exact wm|apply off].
      exact (proj2 (stk_split _ _ lo q _ whole ltac:(unfold q;lia))). }
    assert (errno_word : wz er=wz errno).
    { destruct er_eq as [->|[-> ->]];[reflexivity|symmetry;apply Z_to_bv_bv_unsigned]. }
    rewrite <-errno_word in err'.
    split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
    exists w0,w1,w2,b1,b2,b3,b4,b5,b6,b7,w3,w4,w5,w6,mx. split;[reflexivity|].
    split; [intros cs before;eapply rw_cells_transport;[exact before|exact writes|exact wm|apply off]|].
    eapply (System.restore resv D T open_depth L R st d lb lbl fk lo B ra sp tp fc m mx q sy' er).
    all: change open_depth with 4192 in *; first [eassumption|apply Z.ltb_lt;reflexivity|unfold q;lia].
Qed.
End Syscall.
