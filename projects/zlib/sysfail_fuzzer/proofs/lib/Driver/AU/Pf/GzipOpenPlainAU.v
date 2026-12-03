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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallInstSAU GzCallAU GzOpenSAU GzDpostSeqAU TrampSysStmtSAU TrampSysStmt2SAU F_tramp_sys_lseek F_tramp_sys_fcntl ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenSystemAU GzipOpenSyscallAU.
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
Section Plain.
Context {rc : runConstT} (resv : list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation pre := (@GzOpenSAU.cpreA rc (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA
  C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun L=>H.aresv_ok L resv)).
#[local] Abbreviation post := (@GzOpenSAU.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA
  C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).




#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation changed d sy en := (DState.sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy) en)).


Lemma finish D T dep L R st d lb lbl fk ra sp tp fc lo B m site gp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F r er sy' ms :
  let q:=bv_unsigned sp-176 in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> 0<dep -> 176+dep<=D ->
  P.sys_post psegsAUS AddrAUS.d_fabsent dep [P.errno_ivl tp]
    (fun mx=> C.gzc_sys_cellsA mx sy' /\ rw_cells psegsAUS mx (C.gzc_errno_addrA tp) [C4 (wz er)])
    (wz site) (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms ->
  GzipOpenSyscallAU.returned D site sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d lb lbl fk lo B
    (r,er,sy') (r,changed d sy' er) st R ms.
Proof.
  intros q entry pos depth (w0 & w1 & w2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & w3 & w4 & w5 & w6 & mx
    & -> & writes & wm & inv & stack' & sys' & err').
  pose proof entry as [(_ & _ & _ & _ & sb & sy_pre & _ & _ & floor & _) (thread & _ & _ & _ & B47 & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy_pre) as (_ & whole & room).
  pose proof (@ATOP_lo rc) as high. unfold GzCallAU.GZA_PAGE in floor.
  assert (wordq : bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  rewrite wordq in writes,stack'.
  assert (off : forall k, disjoint_from [(q-dep,q);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);
      P.errno_ivl tp] q k).
  { intros k. cbn [disjoint_from]. rewrite thread.
    let a:=eval vm_compute in (P.SYS_END AddrAUS.d_fabsent) in change (P.SYS_END AddrAUS.d_fabsent) with a.
    let x:=eval vm_compute in (P.errno_ivl (wz C.gzc_RATPA)) in change (P.errno_ivl (wz C.gzc_RATPA)) with x.
    cbv iota;unfold q;lia. }
  assert (whole' : stk psegsAUS mx lo (bv_unsigned sp)).
  { eapply stk_merge; [exact stack'| |unfold q;lia]. eapply stk_transport_disjoint; [|exact writes|exact wm|apply off].
    exact (proj2 (stk_split _ _ lo q _ whole ltac:(unfold q;lia))). }
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  exists w0,w1,w2,b1,b2,b3,b4,b5,b6,b7,w3,w4,w5,w6,mx. split;[reflexivity|].
  split; [intros cs before;eapply rw_cells_transport;[exact before|exact writes|exact wm|apply off]|].
  eapply (System.restore resv D T dep L R st d lb lbl fk lo B ra sp tp fc m mx q sy' er).
  all: first [eassumption|unfold q;lia].
Qed.

Lemma lseek D T L R st d lb lbl fk ra sp tp fc lo B m site gp fd wh
    t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F :
  let q:=bv_unsigned sp-176 in let sy:=DslZlibS.zt_sys (DState.d_t d) in let en:=DslZlibS.zt_errno (DState.d_t d) in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> 176+16<=D -> 0<=T -> 0<=site<2^47 -> site mod 2=0 ->
  -2^31<=fd<2^31 -> -2^31<=wh<2^31 ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>ZHooksS.gh_lseek hk fd 0 wh) d) st
    (GzipOpenSyscallAU.returned D site sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d lb lbl fk lo B
      (SysState.sys_lseek sy en fd 0 wh))
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz fd) (wz 0) (wz wh) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_tramp_sys_lseek) fc None m (seg_rom psegsAUS)).
Proof.
  intros q sy en entry depth ticks bound even fd_range cmd_range.
  destruct (SysState.sys_lseek sy en fd 0 wh) as [[r er] sy'] eqn:model.
  destruct (SysState.sys_lseek sy (bv_unsigned (wz en)) fd 0 wh) as [[ret errno] system'] eqn:physical.
  destruct (U.sys_lseek_e _ _ _ _ _ _ _ _ _ _ _ _ physical model) as [-> [-> eq]].
  eapply GzipOpenSyscallAU.lift with (r:=r) (en:=er) (sy:=sy').
  - cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log].
    now rewrite model.
  - pose proof (System.inside resv D T 16 L R st d lb lbl fk lo B ra sp tp fc m site depth ltac:(lia)
      ticks bound even entry) as inner.
    pose proof inner as [(_ & _ & _ & _ & _ & sys_pre & errno_pre & _) _].
    destruct (System.interceptor resv 16 0 L R st d lb lbl fk lo B (wz site) (wz q) tp fc m ltac:(lia) inner)
      as (_ & image & stack & er_rng & _).
    destruct sys_pre as (sys & stk0 & room & inv & sep2 & thread). destruct errno_pre as (err & sep1 & sep3).
    pose proof (F_tramp_sys_lseek.tramp_sys_lseekSAU_spec R (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz fd) (wz 0) (wz wh) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sy (wz en) fd 0 wh lo sys err stk0 room eq_refl fd_range eq_refl ltac:(lia) eq_refl cmd_range inv sep1 sep2 sep3 thread image stack er_rng) as call.
    rewrite physical in call. eapply evtF_mono;[exact call|].
    intros ms syscall. assert (word : wz er=wz errno).
    { destruct eq as [->|[-> ->]];[reflexivity|symmetry;apply Z_to_bv_bv_unsigned]. }
    eapply (finish D T 16 L R st d lb lbl fk ra sp tp fc lo B m site gp); [exact entry|lia|exact depth|].
    change (P.sys_post psegsAUS AddrAUS.d_fabsent 16 [P.errno_ivl tp]
      (fun mx=>C.gzc_sys_cellsA mx sy' /\ rw_cells psegsAUS mx (C.gzc_errno_addrA tp) [C4 (wz er)])
      (wz site) (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms).
    rewrite word;exact syscall.
Qed.

Lemma fcntl D T L R st d lb lbl fk ra sp tp fc lo B m site gp fd cmd arg
    t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F :
  let q:=bv_unsigned sp-176 in let sy:=DslZlibS.zt_sys (DState.d_t d) in let en:=DslZlibS.zt_errno (DState.d_t d) in
  pre D T L R m st d lb lbl fk ra sp tp fc lo B -> 176+64<=D -> 0<=T -> 0<=site<2^47 -> site mod 2=0 ->
  -2^31<=fd<2^31 -> -2^31<=cmd<2^31 ->
  (forall e, SysState.sys_fcntl sy e fd cmd (P.int_of a2)=SysState.sys_fcntl sy e fd cmd arg) ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>ZHooksS.gh_fcntl hk fd cmd arg) d) st
    (GzipOpenSyscallAU.returned D site sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R m st d lb lbl fk lo B
      (SysState.sys_fcntl sy en fd cmd arg))
    (MS (mkR (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz fd) (wz cmd) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAUS.f_tramp_sys_fcntl) fc None m (seg_rom psegsAUS)).
Proof.
  intros q sy en entry depth ticks bound even fd_range cmd_range arg_ok.
  destruct (SysState.sys_fcntl sy en fd cmd arg) as [[r er] sy'] eqn:model.
  destruct (SysState.sys_fcntl sy (bv_unsigned (wz en)) fd cmd arg) as [[ret errno] system'] eqn:physical.
  destruct (U.sys_fcntl_e _ _ _ _ _ _ _ _ _ _ _ _ physical model) as [-> [-> eq]].
  eapply GzipOpenSyscallAU.lift with (r:=r) (en:=er) (sy:=sy').
  - cbn [ZHooksS.hooksS ZHooksS.gh_fcntl]. unfold ZHooksS.sys_step,ZHooksS.gs0.
    cbn [ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log].
    now rewrite model.
  - pose proof (System.inside resv D T 64 L R st d lb lbl fk lo B ra sp tp fc m site depth ltac:(lia)
      ticks bound even entry) as inner.
    pose proof inner as [(_ & _ & _ & _ & _ & sys_pre & errno_pre & _) _].
    destruct (System.interceptor resv 64 0 L R st d lb lbl fk lo B (wz site) (wz q) tp fc m ltac:(lia) inner)
      as (_ & image & stack & er_rng & _).
    pose proof (F_tramp_sys_fcntl.tramp_sys_fcntlSAU_spec R (wz site) (wz q) gp tp t0 t1 t2 s0 s1 (wz fd) (wz cmd) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m sy (wz en) fd cmd lo sys_pre errno_pre eq_refl fd_range eq_refl cmd_range image stack er_rng) as call.
    rewrite (arg_ok (bv_unsigned (wz en))) in call. rewrite physical in call. eapply evtF_mono;[exact call|].
    intros ms syscall. assert (word : wz er=wz errno).
    { destruct eq as [->|[-> ->]];[reflexivity|symmetry;apply Z_to_bv_bv_unsigned]. }
    eapply (finish D T 64 L R st d lb lbl fk ra sp tp fc lo B m site gp); [exact entry|lia|exact depth|].
    change (P.sys_post psegsAUS AddrAUS.d_fabsent 64 [P.errno_ivl tp]
      (fun mx=>C.gzc_sys_cellsA mx sy' /\ rw_cells psegsAUS mx (C.gzc_errno_addrA tp) [C4 (wz er)])
      (wz site) (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms).
    rewrite word;exact syscall.
Qed.
End Plain.
